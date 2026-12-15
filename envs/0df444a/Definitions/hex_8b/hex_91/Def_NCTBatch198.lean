-- Prove2me | Definitions.hex_8b.hex_91.Def_NCTBatch198
-- name    : NCTBatch198
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:42:55.94138+00:00
-- url     : https://prove2.me/theorems/8b9146b0-4baa-59de-a130-0e087f5f5cea
-- title:
--   Bounds for the Pauli sampler and the readout comparisons
-- statement:
--   Finite parameters specify the Pauli sampler and bound its cost. Estimates along the prefix of a readout compare the distributions and measurements before and after reindexing.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/HidingNormalizerPrefix.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.PauliSamplerParams, MIPRE.Foundations.Introspection.TypedPrefixChainBob, MIPRE.Foundations.Introspection.ReadChainEstimate, MIPRE.Foundations.Introspection.PauliFactorProg, MIPRE.Foundations.Introspection.AuxiliaryReindex.

import Definitions.hex_4d.hex_6a.Def_NCTBatch192
import Definitions.hex_dc.hex_30.Def_NCTBatch191
import Definitions.hex_06.hex_b2.Def_NCTBatch038
import Definitions.hex_02.hex_4b.Def_NCTBatch182

/- MIPRE.Foundations.Introspection.PauliSamplerParams -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Canonical parameters for the executable Pauli sampler

The selector width, field width and point dimension are computed from the
same canonical parameters as the source compiler. The program returns unary
parameters, which are the input format of the uniform field algorithms.
-/

noncomputable section
namespace MIPRE.Introspection.PauliSamplerParameters
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program SourceCompiler

def selectorBits (c lam n : ℕ) : ℕ := (c * canonicalLog lam n + 1).size - 1

theorem registerPower_eq (c lam n : ℕ) :
    registerPower c lam n = 2 ^ selectorBits c lam n := rfl

theorem fieldBits_pos (c lam n : ℕ) : 1 ≤ fieldBits c lam n := by
  unfold fieldBits
  omega

instance fieldBits_neZero (c lam n : ℕ) : NeZero (fieldBits c lam n) :=
  ⟨by have := fieldBits_pos c lam n; omega⟩

theorem fieldBits_odd {c : ℕ} (hc : Even c) (lam n : ℕ) :
    Odd (fieldBits c lam n) := by
  obtain ⟨a, ha⟩ := hc
  refine ⟨a * (canonicalLog lam n - 1).size, ?_⟩
  simp only [fieldBits, ha]
  ring

theorem registerPower_pos (c lam n : ℕ) : 1 ≤ registerPower c lam n := by
  exact Nat.one_le_pow _ _ (by decide)

theorem registerPower_le (c lam n : ℕ) :
    registerPower c lam n ≤ c * canonicalLog lam n + 1 := by
  apply Nat.lt_size.mp
  have h := Nat.size_pos.mpr (show 0 < c * canonicalLog lam n + 1 by omega)
  omega

theorem canonicalLog_lt_registerPower {c : ℕ} (hc : 2 ≤ c) (lam n : ℕ) :
    canonicalLog lam n < registerPower c lam n := by
  let t := canonicalLog lam n
  have hs := Nat.size_pos.mpr (show 0 < c * t + 1 by omega)
  have hp := Nat.lt_size_self (c * t + 1)
  have he : (c * t + 1).size = ((c * t + 1).size - 1) + 1 := by omega
  rw [he, pow_succ] at hp
  change c * t + 1 < registerPower c lam n * 2 at hp
  have hc' : 2 * t ≤ c * t := Nat.mul_le_mul_right t hc
  change t < registerPower c lam n
  omega

theorem fieldBits_le (c lam n : ℕ) :
    fieldBits c lam n ≤ c * canonicalLog lam n + 1 := by
  have hs : (canonicalLog lam n - 1).size ≤ canonicalLog lam n :=
    (Nat.size_le.mpr (Nat.lt_two_pow_self)).trans (Nat.sub_le _ _)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left c hs) 1

theorem selectorBits_le_fieldBits {c : ℕ} (hc : 1 ≤ c) (lam n : ℕ) :
    selectorBits c lam n ≤ fieldBits c lam n := by
  let t := canonicalLog lam n
  let s := (t - 1).size
  have ht : 2 ≤ t := le_max_left _ _
  have hs : 1 ≤ s := Nat.size_pos.mpr (by omega)
  have htPow : t ≤ 2 ^ s := by
    have := Nat.lt_size_self (t - 1)
    change t ≤ 2 ^ (t - 1).size
    omega
  have he : c + s ≤ c * s + 1 := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hc
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hs
    rw [ha, hb]
    nlinarith
  have hp : c * t + 1 ≤ 2 ^ (c * s + 1) := by
    calc
      c * t + 1 ≤ (c + 1) * t := by nlinarith
      _ ≤ 2 ^ c * 2 ^ s := Nat.mul_le_mul Nat.lt_two_pow_self htPow
      _ = 2 ^ (c + s) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (c * s + 1) := Nat.pow_le_pow_right (by decide) he
  have hsize := Nat.size_le_size hp
  rw [Nat.size_pow] at hsize
  change (c * t + 1).size - 1 ≤ c * s + 1
  omega

theorem four_le_registerBits {c : ℕ} (hc : 2 ≤ c) (lam n : ℕ) :
    4 ≤ registerBits c lam n := by
  have hm : 2 ≤ registerPower c lam n := by
    have ht := canonicalLog_lt_registerPower hc lam n
    have h2 : 2 ≤ canonicalLog lam n := le_max_left _ _
    omega
  have hp : 4 ≤ 2 ^ registerPower c lam n :=
    Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hm
  exact hp.trans (Nat.le_mul_of_pos_right _ (fieldBits_pos c lam n))

theorem originalBound_three_le_registerBits {c : ℕ} (hc : 2 ≤ c) (lam n : ℕ) :
    3 * originalBound lam n ≤ registerBits c lam n := by
  have hs : 1 ≤ (canonicalLog lam n - 1).size := Nat.size_pos.mpr (by
    have : 2 ≤ canonicalLog lam n := le_max_left _ _
    omega)
  have hk : 3 ≤ fieldBits c lam n := by
    have := Nat.mul_le_mul hc hs
    unfold fieldBits
    omega
  have hm : lam * n ≤ registerPower c lam n :=
    (le_max_right _ _).trans (canonicalLog_lt_registerPower hc lam n).le
  calc
    3 * originalBound lam n ≤ fieldBits c lam n * 2 ^ registerPower c lam n :=
      Nat.mul_le_mul hk (Nat.pow_le_pow_right (by decide) hm)
    _ = registerBits c lam n := Nat.mul_comm _ _

abbrev Parameters := Unary × Unary × Unary

def parameters (c lam n : ℕ) : Parameters :=
  (unary (fieldBits c lam n), unary (selectorBits c lam n), unary (registerPower c lam n))

/-- Retain the selector width while its power of two is computed. -/
def powerInput : PolyTimeFun (Unary × Unary × Unary) Data :=
  ap₂ treePair (encoded.comp fst)
    (ap₂ treePair (encoded.comp (snd.comp snd)) (encoded.comp fst))

def powerPost : PolyTimeFun (Data × Data) Data :=
  ap₂ treePair (treeHead.comp fst) (ap₂ treePair (treeTail.comp fst) snd)

def prog (c : ℕ) : Prog :=
  .let_ ClockArithmetic.bothUnary (.let_ mulProg (.let_ (parameterSeed c).code
    (.let_ powerInput.code (callWithContext powerUnaryProg powerPost))))

theorem prog_closed (c : ℕ) : (prog c).WellScoped 1 :=
  ⟨ClockArithmetic.bothUnary_closed, mulProg_wellScoped.mono (by omega) _,
    (parameterSeed c).closed.mono (by omega) _, powerInput.closed.mono (by omega) _,
    (callWithContext_closed powerUnaryProg_closed powerPost).mono (by omega) _⟩

theorem prog_runs (c lam n : ℕ) : ∃ time,
    (prog c).Runs (encode (lam, n)) (encode (parameters c lam n)) time := by
  obtain ⟨t₁, _, h₁⟩ := ClockArithmetic.bothUnary_runs lam n
  obtain ⟨t₂, _, h₂⟩ := mulProg_runs lam n
  obtain ⟨t₃, _, h₃⟩ := (parameterSeed c).computes (unary (lam * n))
  have hs : parameterSeed c (unary (lam * n)) =
      (unary (selectorBits c lam n), unary (lam * n), unary (fieldBits c lam n)) := by
    simp only [parameterSeed_apply, length_unary, canonicalLog, selectorBits, fieldBits]
  rw [hs] at h₃
  obtain ⟨t₄, _, h₄⟩ := powerInput.computes
    (unary (selectorBits c lam n), unary (lam * n), unary (fieldBits c lam n))
  have hi : powerInput (unary (selectorBits c lam n), unary (lam * n),
      unary (fieldBits c lam n)) =
      .cons (.ofNat (selectorBits c lam n))
        (.cons (.ofNat (fieldBits c lam n)) (.ofNat (selectorBits c lam n))) := by
    simp [powerInput, encode_unary]
  rw [hi] at h₄
  obtain ⟨t₅, h₅⟩ := powerUnaryProg_runs (selectorBits c lam n)
  obtain ⟨t₆, h₆⟩ := callWithContext_runs powerUnaryProg_closed powerPost _
    (.cons (.ofNat (fieldBits c lam n)) (.ofNat (selectorBits c lam n))) _ t₅ h₅
  have ho : powerPost
      (.cons (.ofNat (fieldBits c lam n)) (.ofNat (selectorBits c lam n)),
        .ofNat (2 ^ selectorBits c lam n)) = encode (parameters c lam n) := by
    simp [powerPost, parameters, encode_prod, encode_unary, registerPower_eq]
  rw [ho] at h₆
  simp only [encode_unary] at h₃
  exact ⟨_, Eval.let_ h₁ (Eval.append_of_wellScoped (Eval.let_ h₂
    (Eval.append_of_wellScoped (Eval.let_ h₃ (Eval.append_of_wellScoped
      (Eval.let_ h₄ (Eval.append_of_wellScoped h₆
        (callWithContext_closed powerUnaryProg_closed powerPost) _))
      ⟨powerInput.closed, (callWithContext_closed powerUnaryProg_closed powerPost).mono
        (by omega) _⟩ _))
      ⟨(parameterSeed c).closed, powerInput.closed.mono (by omega) _,
        (callWithContext_closed powerUnaryProg_closed powerPost).mono (by omega) _⟩ _))
    ⟨mulProg_wellScoped, (parameterSeed c).closed.mono (by omega) _,
      powerInput.closed.mono (by omega) _,
      (callWithContext_closed powerUnaryProg_closed powerPost).mono (by omega) _⟩ _)⟩

end MIPRE.Introspection.PauliSamplerParameters
end

end

/- MIPRE.Foundations.Introspection.TypedPrefixChainBob -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Bob's reported-prefix chain

The same actual oriented tests suffice for the right-party estimate: the loop
at each earlier endpoint supplies the common Alice measurement. No symmetry
of the supplied Pauli decision predicate is required.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the right-party estimates are
the left-party ones in the exchanged model `Ψ.swap`.
-/

noncomputable section

namespace MIPRE.Introspection.TypedEstimates

open Finset Classical
set_option linter.unusedSectionVars false

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]
variable (E : PauliType → PauliType → Bool) (X Z : PauliType)
  (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
  (projectPauli : PauliAnswer → ι → F)
  (D : (ι → F) → (ι → F) → A → A → Bool)
  (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
    PauliAnswer → PauliAnswer → Bool)
  (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
  (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
    POVMIn (ParsedAnswer (ι → F) A PauliAnswer) 𝒜)
  (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
    POVMIn (ParsedAnswer (ι → F) A PauliAnswer) ℬ)
  {ε : ℝ} (hfail : 1 - Ψ.povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)

include hΨ hfail

/-- The actual next edge and the earlier loop compare Bob's two prefix
measurements with the same `8 |E| ε` loss. -/
theorem prefix_chain_step_estimate_bob (w : Bool) (hL : (L w).SupportedOn univ)
    (j : Fin ℓ) (m : ℕ) (hm : m ≤ j.val) (i : ℕ) (hi : i < ℓ - j.val + 1) :
    (∑ z, Ψ.swap.stateSqNorm
      (((MB (.inr (prefixChainType j i, w), 0)).map
        (reportedPrefix (L w) m (prefixChainType j i))).op z -
      ((MB (.inr (prefixChainType j (i + 1), w), 0)).map
        (reportedPrefix (L w) m (prefixChainType j (i + 1)))).op z)) ≤
      8 * (TypeGraph.edges E X Z ℓ).card * ε := by
  have h₁ := aux_agreement_estimate E X Z P (questionCheck L X Z projectPauli D DP)
    Ψ hΨ MA MB hfail (prefixChainType j i) (prefixChainType j (i + 1)) w w
    (prefixChainType_adj X Z E w j i hi)
    (reportedPrefix (L w) m (prefixChainType j i))
    (reportedPrefix (L w) m (prefixChainType j (i + 1)))
    (fun a b hab => prefixChainType_check L X Z projectPauli D
      (fun p s => DP p s 0 0) w hL j m hm i hi hab)
  have h₂ := aux_agreement_estimate E X Z P (questionCheck L X Z projectPauli D DP)
    Ψ hΨ MA MB hfail (prefixChainType j i) (prefixChainType j i) w w
    (TypeGraph.adj_self E X Z (.inr (prefixChainType j i, w)))
    (reportedPrefix (L w) m (prefixChainType j i))
    (reportedPrefix (L w) m (prefixChainType j i))
    (fun a b hab => congrArg (reportedPrefix (L w) m (prefixChainType j i))
      (TypedPredicate.check_consistency L X Z projectPauli D (fun p s => DP p s 0 0) hab))
  have htriangle := same_side_via_common_other Ψ.swap
    (fun z => ((MB (.inr (prefixChainType j i, w), 0)).map
      (reportedPrefix (L w) m (prefixChainType j i))).op z)
    (fun z => ((MB (.inr (prefixChainType j (i + 1), w), 0)).map
      (reportedPrefix (L w) m (prefixChainType j (i + 1)))).op z)
    (fun z => ((MA (.inr (prefixChainType j i, w), 0)).map
      (reportedPrefix (L w) m (prefixChainType j i))).op z)
  simp only [BipartiteModel.xSqNorm_swap] at htriangle
  linarith only [htriangle, h₁, h₂]

/-- Bob's version of the actual prefix chain, in the right-party state norm
used by conditional normalizer replacement. -/
theorem hiding_introspect_prefix_estimate_bob (w : Bool) (hL : (L w).SupportedOn univ)
    (j : Fin ℓ) (m : ℕ) (hm : m ≤ j.val) :
    (∑ z, Ψ.snorm (Ψ.πB
      (((MB (QuestionType.hide w j, 0)).map
        (reportedPrefix (L w) m (.hide j))).op z -
      ((MB (QuestionType.introspect w, 0)).map
        (reportedPrefix (L w) m .introspect)).op z)) ^ 2) ≤
      ((ℓ - j.val + 1 : ℕ) : ℝ) ^ 2 * (8 * (TypeGraph.edges E X Z ℓ).card * ε) := by
  let Q : ℕ → Option (ι → F) → ℬ := fun i z =>
    ((MB (.inr (prefixChainType j i, w), 0)).map
      (reportedPrefix (L w) m (prefixChainType j i))).op z
  have hstep (i : ℕ) (hi : i < ℓ - j.val + 1) :
      (∑ _u : Unit, (1 : ℝ) * ∑ z, Ψ.swap.stateSqNorm (Q i z - Q (i + 1) z)) ≤
        8 * (TypeGraph.edges E X Z ℓ).card * ε := by
    simpa only [Fintype.sum_unique, one_mul, Q] using
      prefix_chain_step_estimate_bob E X Z P L projectPauli D DP Ψ hΨ MA MB hfail
        w hL j m hm i hi
  have hchain := hiding_chain_uniform Ψ.swap (fun _ : Unit => (1 : ℝ))
    (by intro; norm_num) (fun i _ z => Q i z) (ℓ - j.val + 1) hstep
  simpa only [Fintype.sum_unique, one_mul, Q, prefixChainType_zero, prefixChainType_end,
    BipartiteModel.stateSqNorm, BipartiteModel.stateNorm, BipartiteModel.swap_toStateModel,
    BipartiteModel.swap_πA] using hchain

end MIPRE.Introspection.TypedEstimates

end

end

/- MIPRE.Foundations.Introspection.ReadChainEstimate -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Quantitative transport of every dual readout from Hide to Read

The outcome map is chosen before applying the tested consistency estimate.
Consequently the bound is quadratic in the path length and independent of
the size of every answer fibre.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the strategy is a pair of
POVM families in the two players' algebras, and the same-side distances are the model's
`stateSqNorm` of the first player's coarse-grained operators.
-/

noncomputable section

namespace MIPRE.Introspection.TypedEstimates

open Finset Classical
set_option linter.unusedSectionVars false

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]
variable (E : PauliType → PauliType → Bool) (X Z : PauliType)
  (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
  (projectPauli : PauliAnswer → ι → F)
  (D : (ι → F) → (ι → F) → A → A → Bool)
  (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
    PauliAnswer → PauliAnswer → Bool)
  (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
  (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
    POVMIn (ParsedAnswer (ι → F) A PauliAnswer) 𝒜)
  (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
    POVMIn (ParsedAnswer (ι → F) A PauliAnswer) ℬ)
  {ε : ℝ} (hfail : 1 - Ψ.povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)

include hΨ hfail

theorem dual_chain_step_estimate (w : Bool) (hL : (L w).SupportedOn univ)
    (j : Fin ℓ) (m : ℕ) (hm : m ≤ j.val) (i : ℕ) (hi : i < ℓ - j.val) :
    (∑ z, Ψ.stateSqNorm
      ((((MA (.inr (prefixChainType j i, w), 0)).map
        (reportedDual (L w) m (prefixChainType j i))).op z) -
      (((MA (.inr (prefixChainType j (i + 1), w), 0)).map
        (reportedDual (L w) m (prefixChainType j (i + 1)))).op z))) ≤
      8 * (TypeGraph.edges E X Z ℓ).card * ε := by
  have h₁ := aux_agreement_estimate E X Z P (questionCheck L X Z projectPauli D DP)
    Ψ hΨ MA MB hfail (prefixChainType j i) (prefixChainType j (i + 1)) w w
    (prefixChainType_adj X Z E w j i (by omega))
    (reportedDual (L w) m (prefixChainType j i))
    (reportedDual (L w) m (prefixChainType j (i + 1)))
    (fun a b hab => prefixChainType_check_dual L X Z projectPauli D
      (fun p s => DP p s 0 0) w hL j m hm i hi hab)
  have h₂ := aux_agreement_estimate E X Z P (questionCheck L X Z projectPauli D DP)
    Ψ hΨ MA MB hfail (prefixChainType j (i + 1)) (prefixChainType j (i + 1)) w w
    (TypeGraph.adj_self E X Z (.inr (prefixChainType j (i + 1), w)))
    (reportedDual (L w) m (prefixChainType j (i + 1)))
    (reportedDual (L w) m (prefixChainType j (i + 1)))
    (fun a b hab => congrArg (reportedDual (L w) m (prefixChainType j (i + 1)))
      (TypedPredicate.check_consistency L X Z projectPauli D (fun p s => DP p s 0 0) hab))
  have ht := same_side_via_common_other Ψ
    (fun z => (((MA (.inr (prefixChainType j i, w), 0)).map
      (reportedDual (L w) m (prefixChainType j i))).op z))
    (fun z => (((MA (.inr (prefixChainType j (i + 1), w), 0)).map
      (reportedDual (L w) m (prefixChainType j (i + 1)))).op z))
    (fun z => (((MB (.inr (prefixChainType j (i + 1), w), 0)).map
      (reportedDual (L w) m (prefixChainType j (i + 1)))).op z))
  linarith only [ht, h₁, h₂]

/-- Transport one fixed dual readout from its hiding level to Alice's Read. -/
theorem hiding_read_dual_chain_estimate (w : Bool) (hL : (L w).SupportedOn univ)
    (j : Fin ℓ) :
    (∑ z, Ψ.stateSqNorm
      ((((MA (QuestionType.hide w j, 0)).map
        (reportedDual (L w) j.val (.hide j))).op z) -
      (((MA (QuestionType.read w, 0)).map
        (reportedDual (L w) j.val .read)).op z))) ≤
      ((ℓ - j.val : ℕ) : ℝ) ^ 2 * (8 * (TypeGraph.edges E X Z ℓ).card * ε) := by
  let Q : ℕ → Option ((ι → F) × (ι → F)) → 𝒜 := fun i z =>
    (((MA (.inr (prefixChainType j i, w), 0)).map
      (reportedDual (L w) j.val (prefixChainType j i))).op z)
  have hstep (i : ℕ) (hi : i < ℓ - j.val) :
      (∑ _u : Unit, (1 : ℝ) * ∑ z, Ψ.stateSqNorm (Q i z - Q (i + 1) z)) ≤
        8 * (TypeGraph.edges E X Z ℓ).card * ε := by
    simpa only [Fintype.sum_unique, one_mul, Q] using
      dual_chain_step_estimate E X Z P L projectPauli D DP Ψ hΨ MA MB hfail
        w hL j j.val le_rfl i hi
  have hc := hiding_chain_uniform Ψ (fun _ : Unit => (1 : ℝ)) (by intro; norm_num)
    (fun i _ z => Q i z) (ℓ - j.val) hstep
  simpa only [Fintype.sum_unique, one_mul, Q, prefixChainType_zero, prefixChainType_read] using hc

end MIPRE.Introspection.TypedEstimates

end

end

/- MIPRE.Foundations.Introspection.PauliFactorProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The executable Pauli factor query

The field registers are fixed across all types and prefixes. Stage one reads
the seed, stage two the direction, and stage three the points and scalars.
Each field flag is repeated for all of its binary basis coordinates. Invalid
stages return the all-zero mask of the same ambient length.
-/

noncomputable section
namespace MIPRE.Introspection.PauliStageProgram
open Cost Cost.PolyTimeFun SAT

def factorFlags (m r : ℕ) : BitStr :=
  List.replicate m (decide (r = 3)) ++ List.replicate m (decide (r = 3)) ++
    [decide (r = 1)] ++ List.replicate m (decide (r = 2)) ++
    [decide (r = 3), decide (r = 3)]

def factorFlagsProg : PolyTimeFun (Parameters × ℕ) BitStr :=
  let m := snd.comp (snd.comp fst)
  let flag (r : ℕ) := ap₂ ArrayProg.eqNat snd (const r)
  let copies (r : ℕ) := replicate.comp (m.pair (flag r))
  ap₂ append (copies 3) (ap₂ append (copies 3)
    (cons (flag 1) (ap₂ append (copies 2) (cons (flag 3) (cons (flag 3) (const []))))))

theorem factorFlagsProg_apply (p : Parameters) (r : ℕ) :
    factorFlagsProg (p, r) = factorFlags p.2.2.length r := by
  simp [factorFlagsProg, factorFlags, List.append_assoc]
  rw [List.replicate_add]
  simp only [List.append_assoc]

/-- A single total program prints the factor mask for arbitrary unary widths
and dimensions. The selector width is retained in the common parameter tuple. -/
def factorBits : PolyTimeFun (Parameters × ℕ) BitStr :=
  BinaryBlock.flattenProg.comp ((mapWith (replicate.comp (snd.pair fst))).comp
    (factorFlagsProg.pair (fst.comp fst)))

theorem factorBits_apply (p : Parameters) (r : ℕ) :
    factorBits (p, r) =
      ((factorFlags p.2.2.length r).map (fun b => List.replicate p.1.length b)).flatten := by
  simp [factorBits, BinaryBlock.flattenProg_apply, factorFlagsProg_apply]

theorem factorFlags_length (m r : ℕ) : (factorFlags m r).length = 3 * m + 3 := by
  simp [factorFlags]
  omega

theorem factorBits_length (p : Parameters) (r : ℕ) :
    (factorBits (p, r)).length = (3 * p.2.2.length + 3) * p.1.length := by
  rw [factorBits_apply]
  have he (l : BitStr) :
      (l.map (fun b => List.replicate p.1.length b)).flatten.length = l.length * p.1.length := by
    induction l with
    | nil => simp
    | cons b l ih => simp [ih, Nat.add_mul, Nat.add_comm]
  rw [he, factorFlags_length]

end MIPRE.Introspection.PauliStageProgram
end

end

/- MIPRE.Foundations.Introspection.AuxiliaryReindex -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Coordinate transport of adaptive auxiliary registers

These identities transport the actual coordinate bijection, including on
unattained claimed outputs. They do not identify canonical dual representatives.
-/

noncomputable section
namespace MIPRE.Introspection.CLChecks
open Finset CL
variable {F ι κ : Type*} [Field F] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {ℓ : ℕ}

theorem map_compl (e : ι ≃ κ) (S : Finset ι) :
    (Sᶜ).map e.toEmbedding = (S.map e.toEmbedding)ᶜ := by
  ext i
  simp only [mem_map_equiv, mem_compl]

theorem outputPrefix_reindex (e : ι ≃ κ) (P : CLFun F ι ℓ) (k : ℕ) (y : ι → F) :
    (P.reindex e).outputPrefix k (reindexEquiv e y) =
      reindexEquiv e (P.outputPrefix k y) := by
  induction P generalizing k y with
  | zero => cases k <;> simp [CLFun.outputPrefix]
  | cons S L next ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [CLFun.reindex_cons, CLFun.outputPrefix_cons, CLFun.outputPrefix_cons,
        ← map_compl, ← reindexEquiv_proj, ← reindexEquiv_proj,
        LinearEquiv.symm_apply_apply, ih, map_add]

theorem prefixRegister_reindex (e : ι ≃ κ) (P : CLFun F ι ℓ) (k : ℕ) (y : ι → F) :
    prefixRegister (P.reindex e) k (reindexEquiv e y) =
      (prefixRegister P k y).map e.toEmbedding := by
  induction P generalizing k y with
  | zero => cases k <;> simp [prefixRegister]
  | cons S L next ih =>
    cases k with
    | zero => simp [prefixRegister]
    | succ k =>
      rw [CLFun.reindex_cons]
      simp only [prefixRegister]
      rw [← map_compl, ← reindexEquiv_proj, ← reindexEquiv_proj,
        LinearEquiv.symm_apply_apply, ih, map_union]

end MIPRE.Introspection.CLChecks
end

end

/- MIPRE.Foundations.Introspection.PauliSamplerParamsCost -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Execution cost of the canonical Pauli parameters -/

noncomputable section
namespace MIPRE.Introspection.PauliSamplerParameters
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program SourceCompiler ClockArithmetic

def cost (c lam n : ℕ) : ℕ :=
  let u := lam * n
  let j := selectorBits c lam n
  let k := fieldBits c lam n
  let m := registerPower c lam n
  unaryCost lam + unaryCost n + esize lam + esize n + 2 * lam + 2 * n + 20 +
    mulCost lam n + (parameterSeed c).timeBound.eval (2 * u + 1) +
    powerInput.timeBound.eval (2 * j + 2 * u + 2 * k + 5) +
    contextCost powerPost (.ofNat j) (.cons (.ofNat k) (.ofNat j)) (.ofNat m)
      (powerUnaryCost j) + 4

theorem prog_runs_cost (c lam n : ℕ) : ∃ time ≤ cost c lam n,
    (prog c).Runs (encode (lam, n)) (encode (parameters c lam n)) time := by
  obtain ⟨t₁, ht₁, h₁⟩ := bothUnary_runs lam n
  obtain ⟨t₂, ht₂, h₂⟩ := mulProg_runs lam n
  obtain ⟨t₃, ht₃, h₃⟩ := (parameterSeed c).computes (unary (lam * n))
  have hs : parameterSeed c (unary (lam * n)) =
      (unary (selectorBits c lam n), unary (lam * n), unary (fieldBits c lam n)) := by
    simp only [parameterSeed_apply, length_unary, canonicalLog, selectorBits, fieldBits]
  rw [hs] at h₃
  obtain ⟨t₄, ht₄, h₄⟩ := powerInput.computes
    (unary (selectorBits c lam n), unary (lam * n), unary (fieldBits c lam n))
  have hi : powerInput (unary (selectorBits c lam n), unary (lam * n),
      unary (fieldBits c lam n)) =
      .cons (.ofNat (selectorBits c lam n))
        (.cons (.ofNat (fieldBits c lam n)) (.ofNat (selectorBits c lam n))) := by
    simp [powerInput, encode_unary]
  rw [hi] at h₄
  obtain ⟨t₅, ht₅, h₅⟩ := powerUnaryProg_runs_cost (selectorBits c lam n)
  obtain ⟨t₆, ht₆, h₆⟩ := callWithContext_cost powerUnaryProg_closed powerPost _
    (.cons (.ofNat (fieldBits c lam n)) (.ofNat (selectorBits c lam n))) _ t₅ h₅
  have ho : powerPost
      (.cons (.ofNat (fieldBits c lam n)) (.ofNat (selectorBits c lam n)),
        .ofNat (2 ^ selectorBits c lam n)) = encode (parameters c lam n) := by
    simp [powerPost, parameters, encode_prod, encode_unary, registerPower_eq]
  rw [ho] at h₆
  simp only [encode_unary] at h₃
  refine ⟨_, ?_, Eval.let_ h₁ (Eval.append_of_wellScoped (Eval.let_ h₂
    (Eval.append_of_wellScoped (Eval.let_ h₃ (Eval.append_of_wellScoped
      (Eval.let_ h₄ (Eval.append_of_wellScoped h₆
        (callWithContext_closed powerUnaryProg_closed powerPost) _))
      ⟨powerInput.closed, (callWithContext_closed powerUnaryProg_closed powerPost).mono
        (by omega) _⟩ _))
      ⟨(parameterSeed c).closed, powerInput.closed.mono (by omega) _,
        (callWithContext_closed powerUnaryProg_closed powerPost).mono (by omega) _⟩ _))
    ⟨mulProg_wellScoped, (parameterSeed c).closed.mono (by omega) _,
      powerInput.closed.mono (by omega) _,
      (callWithContext_closed powerUnaryProg_closed powerPost).mono (by omega) _⟩ _)⟩
  change t₂ ≤ mulCost lam n at ht₂
  simp only [esize_prod, esize_unary] at ht₃ ht₄
  have hm : 2 ^ selectorBits c lam n = registerPower c lam n := rfl
  rw [hm] at ht₆
  dsimp only [cost, contextCost]
  have harg : 2 * selectorBits c lam n + 1 +
      (2 * (lam * n) + 1 + (2 * fieldBits c lam n + 1) + 1) + 1 =
      2 * selectorBits c lam n + 2 * (lam * n) + 2 * fieldBits c lam n + 5 := by omega
  rw [harg] at ht₄
  omega

/-- A polynomial upper bound for binary-to-unary conversion. -/
def unaryMajorant (v : ℕ) : ℕ :=
  (v + 2) * ((v + 1) * (4 * v + 14) + 7 * (4 * v + 1) + 8 * v + 90)

theorem unaryCost_le {x v : ℕ} (hx : x ≤ v) : unaryCost x ≤ unaryMajorant v := by
  have hsize : x.size ≤ v := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hx
  have henc : esize x ≤ 4 * v + 1 := (esize_nat_le x).trans (by omega)
  unfold unaryCost unaryMajorant
  gcongr

def widthBound (c v : ℕ) : ℕ := c * (v + 2) + 1

def costMajorant (c v : ℕ) : ℕ :=
  let h := widthBound c v
  2 * unaryMajorant v + 2 * (4 * v + 1) + 4 * v + 20 + mulCost v v +
    (parameterSeed c).timeBound.eval (2 * v + 1) +
    powerInput.timeBound.eval (6 * h + 5) +
    (2 * (2 * h + 1) + 2 * (4 * h + 3) + (2 * h + 1) +
      (exponentBitsCost h + unaryMajorant h + 1) +
      powerPost.timeBound.eval (6 * h + 5) + 12) + 4

theorem parameters_le_widthBound {c lam n v : ℕ} (hc : 1 ≤ c) (hu : lam * n ≤ v) :
    fieldBits c lam n ≤ widthBound c v ∧
    selectorBits c lam n ≤ widthBound c v ∧
    registerPower c lam n ≤ widthBound c v := by
  have ht : canonicalLog lam n ≤ v + 2 := by unfold canonicalLog; omega
  have hw : c * canonicalLog lam n + 1 ≤ widthBound c v := by
    unfold widthBound
    gcongr
  have hk := (fieldBits_le c lam n).trans hw
  exact ⟨hk, (selectorBits_le_fieldBits hc lam n).trans hk,
    (registerPower_le c lam n).trans hw⟩

theorem parameters_size_le {c lam n v : ℕ} (hc : 1 ≤ c) (hu : lam * n ≤ v) :
    esize (parameters c lam n) ≤ 6 * widthBound c v + 5 := by
  obtain ⟨hk, hj, hm⟩ := parameters_le_widthBound hc hu
  simp only [parameters, esize_prod, esize_unary]
  omega

theorem cost_le_majorant {c lam n v : ℕ} (hc : 1 ≤ c)
    (hl : lam ≤ v) (hn : n ≤ v) (hu : lam * n ≤ v) :
    cost c lam n ≤ costMajorant c v := by
  obtain ⟨hk, hj, hm⟩ := parameters_le_widthBound hc hu
  have hv : v ≤ widthBound c v := by
    have := Nat.mul_le_mul_right (v + 2) hc
    unfold widthBound
    omega
  have hel : esize lam ≤ 4 * v + 1 := (esize_nat_le lam).trans (by
    have h := (Nat.size_le.mpr Nat.lt_two_pow_self : lam.size ≤ lam)
    omega)
  have hen : esize n ≤ 4 * v + 1 := (esize_nat_le n).trans (by
    have h := (Nat.size_le.mpr Nat.lt_two_pow_self : n.size ≤ n)
    omega)
  have hul := unaryCost_le hl
  have hun := unaryCost_le hn
  have hmm : mulCost lam n ≤ mulCost v v := by unfold mulCost; gcongr
  have hseed := polynomial_eval_mono (parameterSeed c).timeBound
    (show 2 * (lam * n) + 1 ≤ 2 * v + 1 by omega)
  have hinput := polynomial_eval_mono powerInput.timeBound
    (show 2 * selectorBits c lam n + 2 * (lam * n) + 2 * fieldBits c lam n + 5 ≤
      6 * widthBound c v + 5 by omega)
  have hpower : powerUnaryCost (selectorBits c lam n) ≤
      exponentBitsCost (widthBound c v) + unaryMajorant (widthBound c v) + 1 := by
    have hexp : exponentBitsCost (selectorBits c lam n) ≤
        exponentBitsCost (widthBound c v) := by unfold exponentBitsCost; gcongr
    have hu' := unaryCost_le hm
    change unaryCost (2 ^ selectorBits c lam n) ≤ unaryMajorant (widthBound c v) at hu'
    unfold powerUnaryCost
    omega
  have hpost := polynomial_eval_mono powerPost.timeBound
    (show (Data.cons (.ofNat (fieldBits c lam n)) (.ofNat (selectorBits c lam n))).size +
      (Data.ofNat (registerPower c lam n)).size + 1 ≤ 6 * widthBound c v + 5 by
      simp only [Data.size_cons, Data.size_ofNat]
      omega)
  unfold cost costMajorant contextCost
  simp only [Data.size_cons, Data.size_ofNat] at hpost ⊢
  omega

theorem costMajorant_polyBounded (c : ℕ) : PolyBounded (costMajorant c) := by
  unfold costMajorant widthBound unaryMajorant mulCost exponentBitsCost
  repeat' first
    | apply PolyBounded.add
    | apply PolyBounded.mul
    | apply PolyBounded.eval
    | apply PolyBounded.const
    | exact PolyBounded.id

end MIPRE.Introspection.PauliSamplerParameters
end

end

/- MIPRE.Foundations.Introspection.HidingNormalizerPrefix -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The actual hiding normalizer is the propagated question prefix

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the normalizer is an element of
the second player's algebra, and the estimate is in the second player's state norm of the model.
-/

noncomputable section

namespace MIPRE.Introspection.TypedEstimates

open Finset Classical

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
  [Fintype PauliAnswer] [Fintype A] {ℓ : ℕ}

section Normalizer

variable {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]

/-- The actual conditional marginal, including its malformed-answer outcome. -/
def hidingNormalizer (P : CL.CLFun F ι ℓ) (k : ℕ)
    (N : POVMIn (ParsedAnswer (ι → F) A PauliAnswer) R) (y : Option (ι → F)) : R :=
  ∑ z, (N.map (hidingNextLater P k)).op (y, z)

/-- Summing the tested later outcomes gives exactly its reported prefix PVM;
the dummy outcome is included on both sides of the identity. -/
theorem hidingNormalizer_eq_reportedPrefix (P : CL.CLFun F ι ℓ) (k : ℕ) (j : Fin ℓ)
    (N : POVMIn (ParsedAnswer (ι → F) A PauliAnswer) R) (y : Option (ι → F)) :
    hidingNormalizer P k N y = (N.map (reportedPrefix P (k + 1) (.hide j))).op y := by
  have hc : (hidingNextCondition P k : ParsedAnswer (ι → F) A PauliAnswer → _) =
      reportedPrefix P (k + 1) (.hide j) := by
    funext a
    cases a <;> rfl
  rw [← hc]
  have hg : (fun a : ParsedAnswer (ι → F) A PauliAnswer =>
      (hidingNextCondition P k a, (hidingNextLater P k a).2)) = hidingNextLater P k := by
    funext a
    cases a <;> rfl
  have hm := POVMIn.sum_op_map_prod N (hidingNextCondition P k)
    (fun a => (hidingNextLater P k a).2) y
  simp only [hg] at hm
  unfold hidingNormalizer
  convert hm

end Normalizer

variable [Fintype PauliType] [DecidableEq PauliType] [Fintype κ] [DecidableEq κ]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- The actual prefix chain discharges the later hiding normalizer estimate
from the single Introspect-prefix estimate. No assumption about later hiding
operators or a supplied conditional marginal is needed. -/
theorem hidingNormalizer_estimate
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) 𝒜)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) ℬ)
    {ε δ : ℝ} (hfail : 1 - Ψ.povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)
    (w : Bool) (k j : Fin ℓ) (hk : k.val + 1 = j.val)
    (hL : (L w).SupportedOn univ) (Q : Option (ι → F) → ℬ)
    (hintro : ∑ y, Ψ.snorm (Ψ.πB
      (((MB (QuestionType.introspect w, 0)).map
        (reportedPrefix (L w) (k.val + 1) .introspect)).op y - Q y)) ^ 2 ≤ δ) :
    (∑ y, Ψ.snorm (Ψ.πB
      (hidingNormalizer (L w) k.val (MB (QuestionType.hide w j, 0)) y - Q y)) ^ 2) ≤
      2 * (((ℓ - j.val + 1 : ℕ) : ℝ) ^ 2 *
        (8 * (TypeGraph.edges E X Z ℓ).card * ε)) + 2 * δ := by
  have hchain := hiding_introspect_prefix_estimate_bob E X Z P L projectPauli D DP
    Ψ hΨ MA MB hfail w hL j (k.val + 1) (by omega)
  let R (y : Option (ι → F)) :=
    ((MB (QuestionType.introspect w, 0)).map
      (reportedPrefix (L w) (k.val + 1) .introspect)).op y
  have ht := Ψ.sum_snorm_sq_triangle univ
    (fun y => Ψ.πB (hidingNormalizer (L w) k.val (MB (QuestionType.hide w j, 0)) y))
    (fun y => Ψ.πB (R y)) (fun y => Ψ.πB (Q y))
  simp only [← map_sub] at ht
  have hstep : (∑ y, Ψ.snorm (Ψ.πB
      (hidingNormalizer (L w) k.val (MB (QuestionType.hide w j, 0)) y - R y)) ^ 2) ≤
      ((ℓ - j.val + 1 : ℕ) : ℝ) ^ 2 * (8 * (TypeGraph.edges E X Z ℓ).card * ε) := by
    simpa only [hidingNormalizer_eq_reportedPrefix (L w) k.val j, R] using hchain
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left hstep (by norm_num))
    (mul_le_mul_of_nonneg_left hintro (by norm_num)))

end MIPRE.Introspection.TypedEstimates

end

end


