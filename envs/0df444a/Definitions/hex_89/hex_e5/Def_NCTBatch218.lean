-- Prove2me | Definitions.hex_89.hex_e5.Def_NCTBatch218
-- name    : NCTBatch218
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:48:19.113077+00:00
-- url     : https://prove2.me/theorems/89e55e44-375a-562c-8b45-b1221312b431
-- title:
--   Commutator estimates at the initial prefix
-- statement:
--   The prefix observables have controlled commutators on the designated state. The initial invariant records the errors before the induction begins and the preparation program satisfies its time budget.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/DecisionPreparationCost.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.AdaptivePrefixCommutator, MIPRE.Foundations.Introspection.AdaptiveInitialInvariant.

import Definitions.hex_ce.hex_12.Def_NCTBatch208

/- MIPRE.Foundations.Introspection.AdaptivePrefixCommutator -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Global commutators are the actual weighted residual commutators

Only the matching prefix branch contributes to a commutator against a
prefix-supported ideal operator. This identifies the global coarse-readout
error with the exact weighted error used by adaptive mixing. No projectivity
or positivity hypothesis on the residual matrices is needed.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): residual matrices are block
matrices over the remaining register with entries in the auxiliary algebra, and the errors are
state norms of the register model.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical Weyl
set_option linter.unusedSectionVars false

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- A global sum commutes with one prefix-supported operator exactly as its
own prefix branch does. All other products vanish by concrete prefix orthogonality. -/
theorem prefixResidual_reassembled_commutator (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ)
    (M : (y : ι → F) → Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜)
    (y : ι → F) (N : Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜) :
    (∑ z, prefixResidualOp P k z (M z)) * prefixResidualOp P k y N -
      prefixResidualOp P k y N * (∑ z, prefixResidualOp P k z (M z)) =
      prefixResidualOp P k y (M y * N - N * M y) := by
  have hl : (∑ z, prefixResidualOp P k z (M z)) * prefixResidualOp P k y N =
      prefixResidualOp P k y (M y) * prefixResidualOp P k y N := by
    rw [Finset.sum_mul]
    apply Finset.sum_eq_single y
    · intro z _ hzy
      exact prefixResidualOp_orthogonal P hP k z y hzy _ _
    · simp
  have hr : prefixResidualOp P k y N * (∑ z, prefixResidualOp P k z (M z)) =
      prefixResidualOp P k y N * prefixResidualOp P k y (M y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_eq_single y
    · intro z _ hzy
      exact prefixResidualOp_orthogonal P hP k y z hzy.symm _ _
    · simp
  rw [hl, hr, ← prefixResidualOp_mul, ← prefixResidualOp_mul, ← prefixResidualOp_sub]

/-- The global commutation error equals the actual prefix-weighted local
commutation error, even when ideal outcome types depend on the prefix. -/
theorem prefixResidual_reassembled_commutator_sum (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ) [StarModule ℂ 𝒜] (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    {A : Type*} [Fintype A] {B : (ι → F) → Type*} [∀ y, Fintype (B y)]
    (M : (y : ι → F) → A → Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜)
    (N : (y : ι → F) → B y → Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜) :
    (∑ a, ∑ p : (y : ι → F) × B y, (Ξ.reg (ι → F)).stateSqNorm
      ((∑ z, prefixResidualOp P k z (M z a)) * prefixResidualOp P k p.1 (N p.1 p.2) -
        prefixResidualOp P k p.1 (N p.1 p.2) * (∑ z, prefixResidualOp P k z (M z a)))) =
      ∑ y, prefixWeight P k y * ∑ a, ∑ b,
        (Ξ.reg (stageRemaining P k y → F)).stateSqNorm
          (M y a * N y b - N y b * M y a) := by
  simp only [Fintype.sum_sigma, prefixResidual_reassembled_commutator P hP,
    stateSqNorm_prefixResidualOp Ξ P hP]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- Specialization to the actual seed coarse-graining which records the CL
prefix and its next Z coordinates. This is the tested global coarse Z family,
not an independently supplied collection of prefix-local ideals. -/
theorem adaptiveZ_reassembled_commutator_sum (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ) [StarModule ℂ 𝒜] (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    {A : Type*} [Fintype A]
    (M : (y : ι → F) → A → Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜) :
    (∑ a, ∑ p : (y : ι → F) × (Fin (Fintype.card (P.factorOfPrefix k y)) → F),
      (Ξ.reg (ι → F)).stateSqNorm
        ((∑ z, prefixResidualOp P k z (M z a)) *
            smulKron (1 : 𝒜) (readout (adaptiveZOutcome P k) p) -
          smulKron (1 : 𝒜) (readout (adaptiveZOutcome P k) p) *
            (∑ z, prefixResidualOp P k z (M z a)))) =
      ∑ y, prefixWeight P k y * ∑ a, ∑ z,
        (Ξ.reg (stageRemaining P k y → F)).stateSqNorm
          (M y a * registerReadout (stageSplit P hP k y) wZ LinearMap.id z -
            registerReadout (stageSplit P hP k y) wZ LinearMap.id z * M y a) := by
  have hf (p : (y : ι → F) × (Fin (Fintype.card (P.factorOfPrefix k y)) → F)) :
      smulKron (1 : 𝒜) (readout (adaptiveZOutcome P k) p) =
        prefixResidualOp P k p.1
          (registerReadout (stageSplit P hP k p.1) wZ LinearMap.id p.2) :=
    adaptiveZ_readout_factor P hP k p.1 p.2
  simp_rw [hf]
  exact prefixResidual_reassembled_commutator_sum
    (B := fun y => Fin (Fintype.card (P.factorOfPrefix k y)) → F) P hP k Ξ M
    (fun y z => registerReadout (stageSplit P hP k y) wZ LinearMap.id z)

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.AdaptiveInitialInvariant -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Initializing the adaptive residual measurement

At stage zero the used register is empty and the remaining register contains
every coordinate. The original measurement therefore gives the residual
measurement at prefix zero, by explicit coordinate restriction. Impossible
prefixes receive a deterministic malformed answer. Their prefix projectors
vanish, so the original measurement is recovered exactly, including its
malformed-answer operator.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the original measurement is a
POVM of block matrices over the coordinate register `ι → F` with entries in the first player's
algebra `𝒜` (`POVMIn _ (Matrix (ι → F) (ι → F) 𝒜)`), and a residual measurement at the prefix `y`
one of block matrices over the remaining register `stageRemaining P 0 y → F`. At prefix zero it
is the original measurement relabelled along `initialRegisterEquiv`, pushed forward along the
unital `⋆`-homomorphism `submatrixHom` (the `ΦA` of `regRelabel`); at an impossible prefix it is
the register readout of the constant malformed answer, entering as `smulKron 1 _`. The reassembly
through `prefixResidualOp` is an identity of block matrices, checked entry by entry.
-/

noncomputable section
namespace MIPRE.Introspection

open Finset Matrix Classical
set_option linter.unusedSectionVars false

variable {ι F A : Type*} [Fintype ι] [DecidableEq ι]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype A] [DecidableEq A] {ℓ : ℕ}
variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]

theorem prefixRegister_initial (P : CL.CLFun F ι ℓ) (y : ι → F) :
    CLChecks.prefixRegister P 0 y = ∅ := by
  cases P <;> rfl

theorem stageRemaining_initial (P : CL.CLFun F ι ℓ) (y : ι → F) :
    stageRemaining P 0 y = univ := by
  simp only [stageRemaining, prefixRegister_initial, Finset.compl_empty]

/-- The zero-stage remaining register is the actual original coordinate
register, with no choice of an arbitrary basis equivalence. -/
def initialRegisterEquiv (P : CL.CLFun F ι ℓ) (y : ι → F) :
    (stageRemaining P 0 y → F) ≃ (ι → F) where
  toFun u i := u ⟨i, by rw [stageRemaining_initial]; exact mem_univ i⟩
  invFun x i := x i
  left_inv u := by funext i; rfl
  right_inv x := rfl

/-- At stage zero only prefix zero survives, and there are no used-register
indices left to constrain an operator entry. -/
theorem prefixResidualOp_initial_apply (P : CL.CLFun F ι ℓ) (y : ι → F)
    (M : Matrix (stageRemaining P 0 y → F) (stageRemaining P 0 y → F) 𝒜)
    (x x' : ι → F) :
    prefixResidualOp P 0 y M x x' =
      if y = 0 then M (fun i => x i) (fun i => x' i) else 0 := by
  have he : (fun i : CLChecks.prefixRegister P 0 y => x i) =
      (fun i : CLChecks.prefixRegister P 0 y => x' i) := by
    funext i
    have hi : i.val ∈ (∅ : Finset ι) := by
      simpa only [prefixRegister_initial] using i.property
    simp at hi
  rw [prefixResidualOp, regSplitHom_apply, smulKron_apply, Matrix.smul_apply]
  change (Honest.prefixProjector P 0 y (fun i => x i) (fun i => x' i)) •
      M (fun i => x i) (fun i => x' i) = _
  simp only [Honest.prefixProjector, readout, Matrix.diagonal_apply, he, ite_true,
    CL.CLFun.truncate_zero, CL.CLFun.eval_zero]
  by_cases hy : y = 0 <;> simp [hy, eq_comm]

section Measurement

variable [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]

/-- The initial residual measurement retains the complete option-valued
answer alphabet. At an impossible prefix it returns `none` deterministically. -/
def initialResidualPOVM (P : CL.CLFun F ι ℓ)
    (N : POVMIn (Option ((ι → F) × A)) (Matrix (ι → F) (ι → F) 𝒜)) (y : ι → F) :
    POVMIn (Option ((ι → F) × A))
      (Matrix (stageRemaining P 0 y → F) (stageRemaining P 0 y → F) 𝒜) :=
  if y = 0 then
    N.pushforward (submatrixHom (initialRegisterEquiv P y)) (submatrixHom_one _)
  else
    (IsPVMIn.smulKron_one (R := 𝒜) (readout_isPVM (fun _ : stageRemaining P 0 y → F =>
      (none : Option ((ι → F) × A)))).toIn).toPOVMIn

theorem initialResidualPOVM_isPVM (P : CL.CLFun F ι ℓ)
    (N : POVMIn (Option ((ι → F) × A)) (Matrix (ι → F) (ι → F) 𝒜))
    (hN : IsPVMIn N.op) (y : ι → F) :
    IsPVMIn (initialResidualPOVM P N y).op := by
  by_cases hy : y = 0
  · rw [initialResidualPOVM, if_pos hy]
    exact POVMIn.isPVMIn_pushforward _ _ hN
  · rw [initialResidualPOVM, if_neg hy]
    exact IsPVMIn.smulKron_one (readout_isPVM _).toIn

theorem initialResidualPOVM_block (P : CL.CLFun F ι ℓ)
    (N : POVMIn (Option ((ι → F) × A)) (Matrix (ι → F) (ι → F) 𝒜))
    (y : ι → F) (b : Option ((ι → F) × A)) :
    prefixResidualOp P 0 y ((initialResidualPOVM P N y).op b) =
      if y = 0 then N.op b else 0 := by
  ext x x'
  rw [prefixResidualOp_initial_apply]
  by_cases hy : y = 0
  · rw [if_pos hy, if_pos hy, initialResidualPOVM, if_pos hy, POVMIn.pushforward_op,
      submatrixHom_apply, submatrix_apply]
    rfl
  · rw [if_neg hy, if_neg hy, Matrix.zero_apply]

/-- Exact initialization of the full option-valued prefix invariant. No
projectivity or success assumption is required for this algebraic equality. -/
theorem initialResidualPOVM_reassembly (P : CL.CLFun F ι ℓ)
    (N : POVMIn (Option ((ι → F) × A)) (Matrix (ι → F) (ι → F) 𝒜))
    (b : Option ((ι → F) × A)) :
    N.op b = ∑ y, prefixResidualOp P 0 y ((initialResidualPOVM P N y).op b) := by
  simp only [initialResidualPOVM_block, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Every valid residual answer is supported on its claimed initial prefix;
the malformed answer is retained without a zero-operator assumption. -/
theorem initialResidualPOVM_some_support (P : CL.CLFun F ι ℓ)
    (N : POVMIn (Option ((ι → F) × A)) (Matrix (ι → F) (ι → F) 𝒜))
    (y x : ι → F) (a : A) (hy : P.outputPrefix 0 x ≠ y) :
    (initialResidualPOVM P N y).op (some (x, a)) = 0 := by
  have hn : y ≠ 0 := by
    intro he
    exact hy (by simpa only [he] using P.outputPrefix_zero x)
  rw [initialResidualPOVM, if_neg hn, IsPVMIn.toPOVMIn_op]
  ext i j
  simp [readout, smulKron_apply]

/-- Every projective measurement has the concrete initial adaptive form,
with the original ancilla and the full option-valued answer alphabet. -/
theorem exists_initial_residual (P : CL.CLFun F ι ℓ)
    (N : POVMIn (Option ((ι → F) × A)) (Matrix (ι → F) (ι → F) 𝒜))
    (hN : IsPVMIn N.op) :
    ∃ M : (y : ι → F) → POVMIn (Option ((ι → F) × A))
        (Matrix (stageRemaining P 0 y → F) (stageRemaining P 0 y → F) 𝒜),
      (∀ y, IsPVMIn (M y).op) ∧
      (∀ b, N.op b = ∑ y, prefixResidualOp P 0 y ((M y).op b)) ∧
      (∀ y x a, P.outputPrefix 0 x ≠ y → (M y).op (some (x, a)) = 0) :=
  ⟨initialResidualPOVM P N, initialResidualPOVM_isPVM P N hN,
    initialResidualPOVM_reassembly P N, initialResidualPOVM_some_support P N⟩

end Measurement

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.DecisionPreparationCost -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Uniform costs for one shared introspection resource preparation -/

noncomputable section
namespace MIPRE.Introspection.DecisionPreparation
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program SourceCompiler Polynomial

theorem esize_two_pow_le (n : ℕ) : esize (2 ^ n) ≤ 4 * n + 5 := by
  have h := esize_nat_le (2 ^ n)
  rw [Nat.size_pow] at h
  omega

def boundsMajorant (c v : ℕ) : ℕ :=
  let h := PauliSamplerParameters.widthBound c v
  2 * PauliSamplerParameters.unaryMajorant v + 2 * (4*v+1) + 4*v+20 +
    ClockArithmetic.mulCost v v + (parameterSeed c).timeBound.eval (2*v+1) +
    (14*h+9 + (exponentBitsCost h + PauliSamplerParameters.unaryMajorant h+1) +
      parameterPost.timeBound.eval (6*h+5)+12) +
    (16*h+13 + exponentBitsCost h + boundsPost.timeBound.eval (8*h+9)+12)+4

theorem boundsCost_le_majorant {c lam n v : ℕ} (hc : 1 ≤ c)
    (hl : lam ≤ v) (hn : n ≤ v) (hu : lam*n ≤ v) :
    boundsCost c lam n ≤ boundsMajorant c v := by
  obtain ⟨hk,hj,hm⟩ := PauliSamplerParameters.parameters_le_widthBound hc hu
  have hv : v ≤ PauliSamplerParameters.widthBound c v := by
    have := Nat.mul_le_mul_right (v+2) hc
    unfold PauliSamplerParameters.widthBound
    omega
  have hul := PauliSamplerParameters.unaryCost_le hl
  have hun := PauliSamplerParameters.unaryCost_le hn
  have hel := ClockArithmetic.esize_le_value hl
  have hen := ClockArithmetic.esize_le_value hn
  have hmul := ClockArithmetic.mulCost_le hl hn
  have hseed := polynomial_eval_mono (parameterSeed c).timeBound
    (show 2*(lam*n)+1 ≤ 2*v+1 by omega)
  have hpower : powerUnaryCost (PauliSamplerParameters.selectorBits c lam n) ≤
      exponentBitsCost (PauliSamplerParameters.widthBound c v) +
        PauliSamplerParameters.unaryMajorant (PauliSamplerParameters.widthBound c v) + 1 := by
    have hexp : exponentBitsCost (PauliSamplerParameters.selectorBits c lam n) ≤
        exponentBitsCost (PauliSamplerParameters.widthBound c v) := by unfold exponentBitsCost; gcongr
    have hconv := PauliSamplerParameters.unaryCost_le hm
    change ClockArithmetic.unaryCost (2 ^ PauliSamplerParameters.selectorBits c lam n) ≤ _ at hconv
    unfold powerUnaryCost
    omega
  have hparam := polynomial_eval_mono parameterPost.timeBound
    (show 2*(lam*n)+1+(2*fieldBits c lam n+1)+1+(2*registerPower c lam n+1)+1 ≤
      6*PauliSamplerParameters.widthBound c v+5 by omega)
  have htwo := esize_two_pow_le (lam*n)
  have hbound := polynomial_eval_mono boundsPost.timeBound
    (show 2*registerPower c lam n+1+(2*fieldBits c lam n+1)+1+esize (2^(lam*n))+1 ≤
      8*PauliSamplerParameters.widthBound c v+9 by omega)
  have hexp : exponentBitsCost (lam*n) ≤ exponentBitsCost (PauliSamplerParameters.widthBound c v) := by
    unfold exponentBitsCost
    gcongr <;> omega
  have hmul' : ClockArithmetic.mulCost lam n ≤ ClockArithmetic.mulCost v v := by
    unfold ClockArithmetic.mulCost
    gcongr
  unfold boundsCost boundsMajorant contextCost
  change (encode (2^(lam*n))).size ≤ 4*(lam*n)+5 at htwo
  change boundsPost.timeBound.eval
    (2*registerPower c lam n+1+(2*fieldBits c lam n+1)+1+(encode (2^(lam*n))).size+1) ≤ _ at hbound
  simp only [Data.size_cons, Data.size_ofNat]
  change _ + _ + _ + _ + _ + _ + _ + _ + _ ≤ _
  dsimp only [PauliSamplerParameters.selectorBits] at hj hpower
  omega

theorem boundsMajorant_polyBounded (c : ℕ) : PolyBounded (boundsMajorant c) := by
  unfold boundsMajorant PauliSamplerParameters.widthBound PauliSamplerParameters.unaryMajorant
    ClockArithmetic.mulCost exponentBitsCost
  repeat' first
    | apply PolyBounded.add
    | apply PolyBounded.mul
    | apply PolyBounded.eval
    | apply PolyBounded.const
    | exact PolyBounded.id

/-- Cost of appending a result, with input and subroutine costs bounded by
fixed polynomials of the same resource parameter. -/
def appendPoly (arg : PolyTimeFun Data Data) (p q : Polynomial ℕ) : Polynomial ℕ :=
  (appendRoute arg).timeBound.comp p + 3 * arg.timeBound.comp p + 3 * p + q + q +
    treePair.timeBound.comp (p+q+1) + 18

theorem appendStage_runs_poly (arg : PolyTimeFun Data Data) {code : Prog}
    (hcode : code.WellScoped 1) (p q : Polynomial ℕ) (v : ℕ) (x r : Data)
    (hx : x.size ≤ p.eval v) (t : ℕ) (ht : t ≤ q.eval v) (hr : code.Runs (arg x) r t) :
    ∃ time ≤ (appendPoly arg p q).eval v,
      (appendStage arg code).Runs x (.cons x r) time := by
  obtain ⟨s, hs, hout⟩ := call_runs_cost (appendRoute arg) treePair hcode x (arg x) x r
    (q.eval v) t ht rfl hr
  have harg := arg.esize_apply_le x
  have hmarg := polynomial_eval_mono arg.timeBound hx
  have hmroute := polynomial_eval_mono (appendRoute arg).timeBound hx
  have hmpost := polynomial_eval_mono treePair.timeBound
    (Nat.add_le_add_right (Nat.add_le_add_right hx (q.eval v)) 1)
  refine ⟨s, hs.trans ?_, hout⟩
  simp only [appendPoly, eval_add, eval_mul, eval_comp, eval_ofNat, eval_one]
  change (arg x).size ≤ arg.timeBound.eval x.size at harg
  dsimp only [callCost]
  omega

def clockPoly : Polynomial ℕ := ClockArithmetic.clockCostPoly 5
def pauliPoly (c : ℕ) : Polynomial ℕ := (PauliSamplerParameters.costMajorant_polyBounded c).poly
def boundsPoly (c : ℕ) : Polynomial ℕ := (boundsMajorant_polyBounded c).poly
def firstPoly : Polynomial ℕ := appendPoly parameterInput X clockPoly
def secondPoly : Polynomial ℕ := firstPoly +
  appendPoly (inputRaw.comp treeHead) firstPoly ClockSimulation.reindexCostPoly + 1
def thirdPoly (c : ℕ) : Polynomial ℕ := secondPoly +
  appendPoly (parameterInput.comp (treeHead.comp treeHead)) secondPoly (pauliPoly c) + 1
def fourthPoly (c : ℕ) : Polynomial ℕ := thirdPoly c +
  appendPoly (parameterInput.comp (treeHead.comp (treeHead.comp treeHead)))
    (thirdPoly c) (boundsPoly c) + 1
def preparationPoly (c : ℕ) : Polynomial ℕ := fourthPoly c + finish.timeBound.comp (fourthPoly c) + 1

theorem finish_boundsResult (c : ℕ) (z : Data) :
    finish (boundsResult c z) = encode (resources c z) := by
  simp [boundsResult, pauliResult, indexResult, clockResult, finish, origin,
    preparedClock, preparedIndex, preparedParameters, ClockSimulation.reindexed,
    inputIndex, resources, encode_prod, encode_unary]

set_option backward.isDefEq.respectTransparency false in
/-- All preparation work is polynomial in a common bound for the original
input and the one shared clock. The theorem keeps zero parameters separate. -/
theorem prog_runs_poly {c v : ℕ} (hc : 1 ≤ c) (z : Data)
    (hl : 1 ≤ inputLambda z) (hn : 1 ≤ inputIndex z)
    (hz : z.size ≤ v) (hB : ansBound 5 (inputLambda z) (inputIndex z) ≤ v) :
    ∃ time ≤ (preparationPoly c).eval v,
      (prog c).Runs z (encode (resources c z)) time := by
  obtain ⟨hlB, hnB, huB, _⟩ := ClockArithmetic.clock_arguments_le (by decide : 1 ≤ 5) hl hn
  have hlv := hlB.trans hB
  have hnv := hnB.trans hB
  have huv : inputLambda z * inputIndex z ≤ v := by omega
  have hv : 1 ≤ v := hl.trans hlv
  obtain ⟨t₁, ht₁, h₁⟩ := ClockArithmetic.uniformProg_runs 5 (inputLambda z) (inputIndex z)
  have hc₁ := ClockArithmetic.growingClock_cost_le (by decide : 1 ≤ 5) hl hn
  have hc₂ := polynomial_eval_mono (ClockArithmetic.clockCostPoly 5) hB
  have htc : t₁ ≤ clockPoly.eval v := by unfold clockPoly; omega
  obtain ⟨s₁, hts₁, hs₁⟩ := appendStage_runs_poly parameterInput
    (ClockArithmetic.uniformProg_closed 5) X clockPoly v z _
      (by simpa using hz) t₁ htc h₁
  change (clockStage).Runs z (clockResult z) s₁ at hs₁
  change s₁ ≤ firstPoly.eval v at hts₁
  have hz₁ : (clockResult z).size ≤ firstPoly.eval v := hs₁.size_le.trans hts₁
  have hx : (inputRaw z).size ≤ v := (Machine.size_right_le z).trans hz
  have htail : (treeTail (inputRaw z)).size ≤ v :=
    (Machine.size_right_le (inputRaw z)).trans hx
  have hpow := esize_two_pow_le (inputIndex z)
  have hout : (ClockSimulation.reindexed (inputRaw z)).size ≤ 64*v := by
    change esize (2^inputIndex z) + (treeTail (inputRaw z)).size + 1 ≤ 64*v
    omega
  obtain ⟨t₂, ht₂, h₂⟩ := ClockSimulation.reindexProg_runs_cost (inputRaw z)
  have hri := ClockSimulation.reindexCost_le hnv (show (inputRaw z).size ≤ 64*v by omega) hout
  obtain ⟨s₂, hts₂, hs₂⟩ := appendStage_runs_poly (inputRaw.comp treeHead)
    ClockSimulation.reindexProg_closed firstPoly ClockSimulation.reindexCostPoly v
    (clockResult z) _ hz₁ t₂ (ht₂.trans hri) h₂
  change indexStage.Runs (clockResult z) (indexResult z) s₂ at hs₂
  have hz₂ : (indexResult z).size ≤ secondPoly.eval v := by
    have := hs₂.size_le
    simp only [secondPoly, eval_add, eval_one]
    omega
  obtain ⟨t₃, ht₃, h₃⟩ := PauliSamplerParameters.prog_runs_cost c (inputLambda z) (inputIndex z)
  have hp₃ := PauliSamplerParameters.cost_le_majorant hc hlv hnv huv
  have hq₃ := (PauliSamplerParameters.costMajorant_polyBounded c).le_poly_eval v
  obtain ⟨s₃, hts₃, hs₃⟩ := appendStage_runs_poly
    (parameterInput.comp (treeHead.comp treeHead)) (PauliSamplerParameters.prog_closed c)
    secondPoly (pauliPoly c) v (indexResult z) _ hz₂ t₃ (ht₃.trans (hp₃.trans hq₃)) h₃
  change (pauliStage c).Runs (indexResult z) (pauliResult c z) s₃ at hs₃
  have hz₃ : (pauliResult c z).size ≤ (thirdPoly c).eval v := by
    have := hs₃.size_le
    simp only [thirdPoly, eval_add, eval_one]
    omega
  obtain ⟨t₄, ht₄, h₄⟩ := boundsProg_runs_cost c (inputLambda z) (inputIndex z)
  have hp₄ := boundsCost_le_majorant hc hlv hnv huv
  have hq₄ := (boundsMajorant_polyBounded c).le_poly_eval v
  obtain ⟨s₄, hts₄, hs₄⟩ := appendStage_runs_poly
    (parameterInput.comp (treeHead.comp (treeHead.comp treeHead))) (boundsProg_closed c)
    (thirdPoly c) (boundsPoly c) v (pauliResult c z) _ hz₃ t₄ (ht₄.trans (hp₄.trans hq₄)) h₄
  change (boundsStage c).Runs (pauliResult c z) (boundsResult c z) s₄ at hs₄
  have hz₄ : (boundsResult c z).size ≤ (fourthPoly c).eval v := by
    have := hs₄.size_le
    simp only [fourthPoly, eval_add, eval_one]
    omega
  obtain ⟨s₅, hts₅, hs₅⟩ := finish.computes (boundsResult c z)
  have hfin := polynomial_eval_mono finish.timeBound hz₄
  rw [finish_boundsResult] at hs₅
  refine ⟨_, ?_, sequence_runs
    (sequence_closed (appendStage_closed _ ClockSimulation.reindexProg_closed)
      (sequence_closed (appendStage_closed _ (PauliSamplerParameters.prog_closed c))
        (sequence_closed (appendStage_closed _ (boundsProg_closed c)) finish.closed))) hs₁
      (sequence_runs (sequence_closed (appendStage_closed _ (PauliSamplerParameters.prog_closed c))
        (sequence_closed (appendStage_closed _ (boundsProg_closed c)) finish.closed)) hs₂
        (sequence_runs (sequence_closed (appendStage_closed _ (boundsProg_closed c)) finish.closed) hs₃
          (sequence_runs finish.closed hs₄ hs₅)))⟩
  simp only [preparationPoly, fourthPoly, thirdPoly, secondPoly,
    eval_add, eval_one, eval_comp] at hts₂ hts₃ hts₄ hfin ⊢
  change s₅ ≤ finish.timeBound.eval (boundsResult c z).size at hts₅
  omega

def kernelPoly (c : ℕ) (kernel : PolyTimeFun KernelInput Bool) : Polynomial ℕ :=
  preparationPoly c + kernel.timeBound.comp (preparationPoly c) + 1

def compiledPoly (c : ℕ) (kernel : PolyTimeFun KernelInput Bool) : Polynomial ℕ :=
  kernelPoly c kernel + X + 2

theorem kernelProg_runs_poly {c v : ℕ} (hc : 1 ≤ c)
    (kernel : PolyTimeFun KernelInput Bool) (M : Metadata) (x : Data)
    (hl : 1 ≤ M.2) (hn : 1 ≤ ClockSimulation.indexReader x)
    (hz : esize M + x.size + 1 ≤ v)
    (hB : ansBound 5 M.2 (ClockSimulation.indexReader x) ≤ v) :
    ∃ time ≤ (kernelPoly c kernel).eval v,
      (kernelProg c kernel).Runs (.cons (encode M) x)
        (encode (kernel (kernelInput c M x))) time := by
  have hmeta : inputLambda (.cons (encode M) x) = M.2 := by
    rcases M with ⟨⟨S,D⟩,lam⟩
    exact inputLambda_canonical S D lam x
  obtain ⟨s, hs, hr⟩ := prog_runs_poly hc (.cons (encode M) x)
    (by simpa only [hmeta] using hl) hn hz
      (by simpa only [hmeta, inputIndex_canonical] using hB)
  rw [← encode_kernelInput] at hr
  obtain ⟨t, ht, htRun⟩ := kernel.computes (kernelInput c M x)
  have hsize : esize (kernelInput c M x) ≤ (preparationPoly c).eval v := hr.size_le.trans hs
  have he := polynomial_eval_mono kernel.timeBound hsize
  refine ⟨_, ?_, sequence_runs kernel.closed hr htRun⟩
  simp only [kernelPoly, eval_add, eval_comp, eval_one]
  omega

/-- The actual binary compiler has only additive metadata-specialization
overhead beyond the prepared, fixed polynomial-time kernel. -/
theorem compiler_runs_poly {c v : ℕ} (hc : 1 ≤ c)
    (kernel : PolyTimeFun KernelInput Bool) (M : Metadata) (x : Data)
    (hl : 1 ≤ M.2) (hn : 1 ≤ ClockSimulation.indexReader x)
    (hz : esize M + x.size + 1 ≤ v)
    (hB : ansBound 5 M.2 (ClockSimulation.indexReader x) ≤ v) :
    ∃ time ≤ (compiledPoly c kernel).eval v,
      (compiler c kernel M).Runs x (encode (kernel (kernelInput c M x))) time := by
  obtain ⟨t, ht, hr⟩ := kernelProg_runs_poly hc kernel M x hl hn hz hB
  refine ⟨_, ?_, hardcode_time (kernelProg_closed c kernel) hr⟩
  change t + (encode M).size + x.size + 3 ≤ _
  simp only [compiledPoly, eval_add, eval_X, eval_ofNat]
  change (encode M).size + x.size + 1 ≤ v at hz
  omega

end MIPRE.Introspection.DecisionPreparation

end
end


