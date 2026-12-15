-- Prove2me | Definitions.hex_ce.hex_12.Def_NCTBatch208
-- name    : NCTBatch208
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:47:24.008482+00:00
-- url     : https://prove2.me/theorems/ce128683-ac1e-5f2b-975c-f4ff6fb47e69
-- title:
--   Adaptive prefix measurements and the sampling routines
-- statement:
--   An adaptive prefix determines the next family of measurements. The scanning and sampling routines realize the auxiliary conditional laws. The corresponding mixing estimates control the state at the next step.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/AuxiliaryHidingBoundaryProgram.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.AdaptivePrefixMeasurement, MIPRE.Foundations.Introspection.AuxiliaryScanCorrect, MIPRE.Foundations.Introspection.AdaptivePrefixMixing, MIPRE.Foundations.Introspection.AuxiliarySamplingCorrect, MIPRE.Foundations.Introspection.SourcePaddingQueryProg.

import Definitions.hex_58.hex_85.Def_NCTBatch202
import Definitions.hex_4d.hex_6a.Def_NCTBatch192
import Definitions.hex_1f.hex_92.Def_NCTBatch161
import Definitions.hex_c0.hex_92.Def_NCTBatch174
import Definitions.hex_aa.hex_c7.Def_NCTBatch115
import Definitions.hex_8b.hex_91.Def_NCTBatch198
import Definitions.hex_a4.hex_e5.Def_NCTBatch197

/- MIPRE.Foundations.Introspection.AdaptivePrefixMeasurement -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Reassembling measurements across actual adaptive CL prefixes

The CL prefix projectors give orthogonal branches even though their coordinate
splits depend on the prefix. Residual PVMs therefore assemble to a genuine PVM,
and recombining a common answer alphabet preserves exactly the weighted
residual error, with no number-of-prefixes factor.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): a residual operator at the
prefix `y` is a block matrix over the remaining register with entries in any algebra, reinserted
behind the prefix projector by `prefixResidualOp`; residual measurements are measurements of these
block matrices (`IsPVMIn`, `POVMIn`), their errors are measured on the register model `Ξ.reg` of the
remaining coordinates, and the reinserted residual POVMs form one POVM of block matrices over the
ambient register (`prefixResidualPOVM`), nonnegative because `prefixResidualOp` is the
`⋆`-homomorphism `regSplitHom` applied to `smulKron M Q` with `Q` a projector
(`prefixResidualOp_nonneg`). The exact additivity of errors over the prefix branches holds on any
model whose first player's algebra is the block matrices over the ambient register.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical Honest
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]

/-- Reinsertion commutes with the adjoint: the prefix projector is self-adjoint. -/
theorem prefixResidualOp_conjTranspose [StarModule ℂ 𝒜] (P : CL.CLFun F ι ℓ) (k : ℕ)
    (y : ι → F) (M : Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F) _ 𝒜) :
    prefixResidualOp P k y (star M) = star (prefixResidualOp P k y M) := by
  rw [prefixResidualOp, prefixResidualOp, ← map_star, star_smulKron]
  have hq : (prefixProjector P k y)ᴴ = prefixProjector P k y :=
    (readout_isPVM _).isSelfAdjoint y
  rw [hq]

/-- Residual operators from distinct prefixes have disjoint support in the
one ambient register, despite their different local coordinate types. -/
theorem prefixResidualOp_orthogonal (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y z : ι → F) (hyz : y ≠ z)
    (M : Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F) _ 𝒜)
    (N : Matrix (↥((CLChecks.prefixRegister P k z)ᶜ) → F) _ 𝒜) :
    prefixResidualOp P k y M * prefixResidualOp P k z N = 0 := by
  let Q (x : ι → F) : Matrix (ι → F) (ι → F) 𝒜 := smulKron 1 (hidingPrefixOp P k (some x))
  have hM : prefixResidualOp P k y M * Q y = prefixResidualOp P k y M := by
    dsimp only [Q]
    rw [← prefixResidualOp_one P hP, ← prefixResidualOp_mul, mul_one]
  have hN : Q z * prefixResidualOp P k z N = prefixResidualOp P k z N := by
    dsimp only [Q]
    rw [← prefixResidualOp_one P hP, ← prefixResidualOp_mul, one_mul]
  have hQ : Q y * Q z = 0 := by
    simp only [Q, hidingPrefixOp_some, smulKron_mul, one_mul]
    rw [(readout_isPVM (P.truncate k).eval).orthogonal hyz, smulKron_zero_right]
  calc
    _ = (prefixResidualOp P k y M * Q y) * (Q z * prefixResidualOp P k z N) := by rw [hM, hN]
    _ = prefixResidualOp P k y M * (Q y * Q z) * prefixResidualOp P k z N := by
      simp only [mul_assoc]
    _ = 0 := by rw [hQ, mul_zero, zero_mul]

/-- The reinserted residual operators of a family of residual measurements sum to one: the prefix
projectors over all prefixes do. -/
theorem sum_prefixResidualOp_eq_one (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) {A : (ι → F) → Type*} [∀ y, Fintype (A y)]
    (M : (y : ι → F) → A y → Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F)
      (↥((CLChecks.prefixRegister P k y)ᶜ) → F) 𝒜)
    (hM : ∀ y, ∑ a, M y a = 1) :
    ∑ y, ∑ a, prefixResidualOp P k y (M y a) = 1 := by
  simp_rw [← prefixResidualOp_sum, hM, prefixResidualOp_one P hP, hidingPrefixOp_some]
  rw [← smulKron_sum_right, (readout_isPVM (P.truncate k).eval).sum_eq_one, smulKron_one_one]

/-- Prefix-indexed residual PVMs give a projective joint measurement on the
ambient register. Residual answer alphabets may depend on the prefix. -/
theorem prefixResidual_isPVM [StarModule ℂ 𝒜] (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) {A : (ι → F) → Type*} [∀ y, Fintype (A y)]
    (M : (y : ι → F) → A y → Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F)
      (↥((CLChecks.prefixRegister P k y)ᶜ) → F) 𝒜)
    (hM : ∀ y, IsPVMIn (M y)) :
    IsPVMIn (fun p : (y : ι → F) × A y => prefixResidualOp P k p.1 (M p.1 p.2)) where
  star_eq p := by rw [← prefixResidualOp_conjTranspose, (hM p.1).star_eq]
  idem p := by rw [← prefixResidualOp_mul, (hM p.1).idem]
  sum_eq_one := by
    rw [Fintype.sum_sigma]
    exact sum_prefixResidualOp_eq_one P hP k M fun y => (hM y).sum_eq_one
  orthogonal {p q} hpq := by
    obtain ⟨y, a⟩ := p
    obtain ⟨z, b⟩ := q
    by_cases hyz : y = z
    · subst hyz
      have hab : a ≠ b := fun hab => hpq (hab ▸ rfl)
      dsimp only
      rw [← prefixResidualOp_mul, (hM y).orthogonal hab, prefixResidualOp, smulKron_zero_left,
        map_zero]
    · exact prefixResidualOp_orthogonal P hP k y z hyz _ _

/-- If the answer alphabet is shared, the ambient PVM can forget its prefix
label and report only the common answer. -/
theorem prefixResidual_reassembled_isPVM [StarModule ℂ 𝒜] (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ) {A : Type*} [Fintype A]
    (M : (y : ι → F) → A → Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F)
      (↥((CLChecks.prefixRegister P k y)ᶜ) → F) 𝒜)
    (hM : ∀ y, IsPVMIn (M y)) :
    IsPVMIn (fun a => ∑ y, prefixResidualOp P k y (M y a)) where
  star_eq a := by
    rw [star_sum]
    simp_rw [← prefixResidualOp_conjTranspose, (hM _).star_eq]
  idem a := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum, Finset.sum_eq_single y]
    · rw [← prefixResidualOp_mul, (hM y).idem]
    · intro z _ hzy
      exact prefixResidualOp_orthogonal P hP k y z hzy.symm _ _
    · simp
  sum_eq_one := by
    rw [Finset.sum_comm]
    exact sum_prefixResidualOp_eq_one P hP k M fun y => (hM y).sum_eq_one
  orthogonal {a b} hab := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hyz : y = z
    · subst hyz
      rw [← prefixResidualOp_mul, (hM y).orthogonal hab, prefixResidualOp, smulKron_zero_left,
        map_zero]
    · exact prefixResidualOp_orthogonal P hP k y z hyz _ _

section Reinserted

variable [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]

/-- A nonnegative residual operator stays nonnegative behind its prefix projector: it is the image
of `M ⊗ Q`, with `Q` a projector, under the `⋆`-homomorphism of the coordinate split. -/
theorem prefixResidualOp_nonneg (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F)
    {M : Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F) _ 𝒜} (hM : 0 ≤ M) :
    0 ≤ prefixResidualOp P k y M := by
  have hsa : (prefixProjector P k y)ᴴ = prefixProjector P k y :=
    (readout_isPVM _).isSelfAdjoint y
  have hid : prefixProjector P k y * prefixProjector P k y = prefixProjector P k y :=
    (readout_isPVM _).idem y
  have hQ : (prefixProjector P k y)ᴴ * prefixProjector P k y = prefixProjector P k y := by
    rw [hsa, hid]
  have h := OrderHomClass.mono (regSplitHom (A := 𝒜) (ambientSplit (CLChecks.prefixRegister P k y)))
    (smulKron_nonneg_of_proj hM hQ)
  rwa [map_zero] at h

/-- **The residual POVMs reinserted behind their actual adaptive prefix projectors**: one POVM of
the ambient register, whose outcome records the prefix. Residual answer alphabets may depend on
the prefix. -/
def prefixResidualPOVM (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ) (k : ℕ)
    {A : (ι → F) → Type*} [∀ y, Fintype (A y)]
    (M : (y : ι → F) → POVMIn (A y) (Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F)
      (↥((CLChecks.prefixRegister P k y)ᶜ) → F) 𝒜)) :
    POVMIn ((y : ι → F) × A y) (Matrix (ι → F) (ι → F) 𝒜) where
  mats p := ⟨prefixResidualOp P k p.1 ((M p.1).op p.2), by
    rw [selfAdjoint.mem_iff, ← prefixResidualOp_conjTranspose, (M p.1).star_op]⟩
  nonneg p := Subtype.coe_le_coe.mp (prefixResidualOp_nonneg P k p.1 ((M p.1).op_nonneg p.2))
  normalized := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    change ∑ p : (y : ι → F) × A y, prefixResidualOp P k p.1 ((M p.1).op p.2) = 1
    rw [Fintype.sum_sigma]
    exact sum_prefixResidualOp_eq_one P hP k (fun y => (M y).op) fun y => (M y).sum_op)

@[simp]
theorem prefixResidualPOVM_op (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ) (k : ℕ)
    {A : (ι → F) → Type*} [∀ y, Fintype (A y)]
    (M : (y : ι → F) → POVMIn (A y) (Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F)
      (↥((CLChecks.prefixRegister P k y)ᶜ) → F) 𝒜)) (p : (y : ι → F) × A y) :
    (prefixResidualPOVM P hP k M).op p = prefixResidualOp P k p.1 ((M p.1).op p.2) := rfl

/-- Reinserted residual PVMs form a PVM. -/
theorem prefixResidualPOVM_isPVM (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ) (k : ℕ)
    {A : (ι → F) → Type*} [∀ y, Fintype (A y)]
    (M : (y : ι → F) → POVMIn (A y) (Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F)
      (↥((CLChecks.prefixRegister P k y)ᶜ) → F) 𝒜)) (hM : ∀ y, IsPVMIn (M y).op) :
    IsPVMIn (prefixResidualPOVM P hP k M).op :=
  prefixResidual_isPVM P hP k (fun y => (M y).op) hM

end Reinserted

variable [StarModule ℂ 𝒜] {𝒞 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring ℬ]
  [StarRing ℬ] [Algebra ℂ ℬ]

/-- Orthogonal prefix branches add their squared errors exactly, on any model whose first
player's algebra is the block matrices over the ambient register. No projectivity or
self-adjointness is required of the residual errors. -/
theorem stateSqNorm_sum_prefixResidualOp (Ψ : BipartiteModel 𝒞 (Matrix (ι → F) (ι → F) 𝒜) ℬ)
    (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ) (k : ℕ)
    (M : (y : ι → F) → Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F)
      (↥((CLChecks.prefixRegister P k y)ᶜ) → F) 𝒜) :
    Ψ.stateSqNorm (∑ y, prefixResidualOp P k y (M y)) =
      ∑ y, Ψ.stateSqNorm (prefixResidualOp P k y (M y)) := by
  have hg : star (∑ y, prefixResidualOp P k y (M y)) *
      (∑ y, prefixResidualOp P k y (M y)) =
      ∑ y, star (prefixResidualOp P k y (M y)) * prefixResidualOp P k y (M y) := by
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_eq_single y
    · intro z _ hzy
      rw [← prefixResidualOp_conjTranspose]
      exact prefixResidualOp_orthogonal P hP k y z hzy.symm _ _
    · simp
  rw [Ψ.stateSqNorm_eq, hg, map_sum, Ψ.qform_sum]
  exact Finset.sum_congr rfl fun y _ => (Ψ.stateSqNorm_eq _).symm

/-- Forgetting the prefix label preserves the exact conditional error law.
This is the concrete gluing step needed after local mixing and dilation. -/
theorem prefixResidual_reassembled_distance (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ) {A : Type*} [Fintype A]
    (M N : (y : ι → F) → A → Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F)
      (↥((CLChecks.prefixRegister P k y)ᶜ) → F) 𝒜) :
    (∑ a, (Ξ.reg (ι → F)).stateSqNorm
      ((∑ y, prefixResidualOp P k y (M y a)) - ∑ y, prefixResidualOp P k y (N y a))) =
      ∑ y, prefixWeight P k y * ∑ a,
        (Ξ.reg (↥((CLChecks.prefixRegister P k y)ᶜ) → F)).stateSqNorm (M y a - N y a) := by
  simp_rw [← Finset.sum_sub_distrib, ← prefixResidualOp_sub,
    stateSqNorm_sum_prefixResidualOp _ P hP, stateSqNorm_prefixResidualOp Ξ P hP]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.AuxiliaryScanCorrect -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Correctness of the actual attained-prefix scan

The only query hypotheses are the source interface's legal-prefix clauses.
The returned witness proves the next call is legal. Honest outputs pass all
stages, while arbitrary malformed or unattainable claims may be rejected.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryScan
open Cost LowDegree.BinaryLinear CLChecks
variable {n ℓ : ℕ}

theorem earlier_attained {P : CL.CLFun CL.𝔽₂ (Fin n) ℓ} {T : Finset (Fin n)}
    (hP : P.SupportedOn T) {j k : ℕ} (hj : j ≤ k) (y x : Fin n → CL.𝔽₂)
    (hx : (P.truncate k).eval x = P.outputPrefix k y) :
    (P.truncate j).eval x = P.outputPrefix j y := by
  have he : P.outputPrefix k (P.eval x) = P.outputPrefix k y :=
    (hP.outputPrefix_eval k x).trans hx
  have h := congrArg (P.outputPrefix j) he
  rw [outputPrefix_outputPrefix hP _ hj, outputPrefix_outputPrefix hP _ hj,
    hP.outputPrefix_eval] at h
  exact h

theorem stage_of_attained_next {P : CL.CLFun CL.𝔽₂ (Fin n) ℓ} {T : Finset (Fin n)}
    (hP : P.SupportedOn T) (k : ℕ) (y x : Fin n → CL.𝔽₂)
    (hx : (P.truncate (k + 1)).eval x = P.outputPrefix (k + 1) y) :
    P.mapOfPrefix k (P.outputPrefix k y) x = CL.proj (P.factorOfPrefix k y) y := by
  have hp := earlier_attained hP (Nat.le_succ k) y x hx
  have hs := truncate_eval_step hP k x
  rw [hx, hp, ← CL.RegLinear.toLinearMap_apply, stageLinear_toLinearMap,
    AuxiliaryPrefix.outputPrefix_step hP] at hs
  exact (add_left_cancel hs).symm

def QueriesCorrectAt (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (ctx : AuxiliarySource.Context)
    (P : CL.CLFun CL.𝔽₂ (Fin n) ℓ) (k : ℕ) : Prop :=
  ∀ u : Fin n → CL.𝔽₂, (∃ x, (P.truncate k).eval x = u) →
    f (contextAt ctx (k + 1) (CL.toBits u)) = CL.indicatorBits (P.factorOfPrefix k u) ∧
    m (contextAt ctx (k + 1) (CL.toBits u)) = matrixBits (LinearMap.toMatrix' (P.mapOfPrefix k u))

theorem stage_at_claimed (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (ctx : AuxiliarySource.Context)
    {P : CL.CLFun CL.𝔽₂ (Fin n) ℓ} {T : Finset (Fin n)} (hP : P.SupportedOn T)
    (k : ℕ) (y x : Fin n → CL.𝔽₂) (hx : (P.truncate k).eval x = P.outputPrefix k y)
    (hq : QueriesCorrectAt f m ctx P k) :
    stage f m (contextAt ctx (k + 1) (CL.toBits (P.outputPrefix k y)), CL.toBits y, CL.toBits x) =
      let v := CL.proj (P.factorOfPrefix k y) y
      let L := P.mapOfPrefix k (P.outputPrefix k y)
      let z := AuxiliaryPrefix.solveStage L v
      (decide (L z = v), CL.toBits (P.outputPrefix (k + 1) y),
        CL.toBits (AuxiliaryPrefix.replaceSeed P k (P.outputPrefix k y) x z)) := by
  obtain ⟨hf, hm⟩ := hq _ ⟨x, hx⟩
  rw [factorOfPrefix_outputPrefix hP] at hf
  rw [stage_correct f m _ _ _ _ _ _ rfl hf hm]
  dsimp only
  rw [AuxiliaryPrefix.outputPrefix_step hP, AuxiliaryPrefix.replaceSeed,
    factorOfPrefix_outputPrefix hP]

/-- A successful scan gives both the claimed prefix and a seed witnessing it. -/
theorem program_sound (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (ctx : AuxiliarySource.Context)
    {P : CL.CLFun CL.𝔽₂ (Fin n) ℓ} {T : Finset (Fin n)} (hP : P.SupportedOn T)
    (y : Fin n → CL.𝔽₂) (k : ℕ) (hq : ∀ j < k, QueriesCorrectAt f m ctx P j)
    (hok : (program f m k (ctx, CL.toBits y)).1 = true) :
    ∃ x, program f m k (ctx, CL.toBits y) =
      (true, CL.toBits (P.outputPrefix k y), CL.toBits x) ∧
      (P.truncate k).eval x = P.outputPrefix k y := by
  induction k with
  | zero =>
    refine ⟨0, ?_, by simp⟩
    rw [program_zero, zeros_toBits]
    simp
  | succ k ih =>
    have hp : (program f m k (ctx, CL.toBits y)).1 = true := by
      by_contra hn
      have hb : (program f m k (ctx, CL.toBits y)).1 = false := Bool.eq_false_iff.mpr hn
      rw [program_succ] at hok
      generalize hs : program f m k (ctx, CL.toBits y) = s at *
      rcases s with ⟨b, u, x⟩
      simp only at hb
      rw [advance_apply, hb] at hok
      contradiction
    obtain ⟨x, he, hx⟩ := ih (fun j hj => hq j (by omega)) hp
    have hs := stage_at_claimed f m ctx hP k y x hx (hq k (by omega))
    have hp' : program f m (k + 1) (ctx, CL.toBits y) =
        stage f m (contextAt ctx (k + 1) (CL.toBits (P.outputPrefix k y)),
          CL.toBits y, CL.toBits x) := by
      rw [program_succ, he, advance_apply]
      rfl
    have hr := hp'.trans hs
    rw [hr] at hok
    dsimp only at hok
    have hz := of_decide_eq_true hok
    refine ⟨AuxiliaryPrefix.replaceSeed P k (P.outputPrefix k y) x
      (AuxiliaryPrefix.solveStage (P.mapOfPrefix k (P.outputPrefix k y))
        (CL.proj (P.factorOfPrefix k y) y)), ?_, ?_⟩
    · rw [hr]
      simp only [hz, decide_true]
    · exact AuxiliaryPrefix.extend_claimed hP k y x _ hx hz

/-- Hiding answers only need the prefix requested at their own level to be
attainable; the unvisited components are unrestricted. -/
theorem program_complete (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (ctx : AuxiliarySource.Context)
    {P : CL.CLFun CL.𝔽₂ (Fin n) ℓ} {T : Finset (Fin n)} (hP : P.SupportedOn T)
    (y : Fin n → CL.𝔽₂) (k : ℕ) (hq : ∀ j < k, QueriesCorrectAt f m ctx P j)
    (ha : ∃ x, (P.truncate k).eval x = P.outputPrefix k y) :
    (program f m k (ctx, CL.toBits y)).1 = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨x, hx⟩ := ha
    have hp := ih (fun j hj => hq j (by omega))
      ⟨x, earlier_attained hP (Nat.le_succ k) y x hx⟩
    obtain ⟨z, he, hz⟩ := program_sound f m ctx hP y k
      (fun j hj => hq j (by omega)) hp
    have hs := stage_at_claimed f m ctx hP k y z hz (hq k (by omega))
    rw [program_succ, he, advance_apply]
    simp only [if_true]
    rw [hs]
    dsimp only
    apply decide_eq_true
    exact AuxiliaryPrefix.solveStage_correct _ _ ⟨x, stage_of_attained_next hP k y x hx⟩

end MIPRE.Introspection.AuxiliaryScan
end

end

/- MIPRE.Foundations.Introspection.AdaptivePrefixMixing -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Mixing on the actual adaptive continuation

The prefix law, next linear map, and remaining coordinates are computed from
the CL presentation. Full-carrier errors of prefix-conditioned operators
give the weighted hypotheses of mixing exactly. The constructed residual
POVM acts on the complement of the next prefix, with the original ancilla.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the full-carrier errors are
measured in the register model `Ξ.reg (ι → F)`, and a residual operator at the prefix `y` is a
block matrix over the unvisited register `stageRemaining P k y → F` with entries in the first
player's algebra, whose error is measured in the residual model
`Ξ.reg (stageRemaining P k y → F)`. Ambient mixing is applied to the one model `Ξ` with this
prefix-dependent family of registers, weighted by the prefix law. The constructed POVMs are block
matrices over the next unvisited register, entering along the split as
`regSplitHom (stageSplit P hP k y) (smulKron _ _)`.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Weyl Classical
set_option linter.unusedSectionVars false

variable {ι F A : Type*} [Fintype ι] [DecidableEq ι]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype A] [DecidableEq A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ]

/-- The unvisited coordinates at an actual claimed prefix. -/
abbrev stageRemaining (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F) : Finset ι :=
  (CLChecks.prefixRegister P k y)ᶜ

theorem stageFactor_subset_remaining (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ) (y : ι → F) :
    P.factorOfPrefix k y ⊆ stageRemaining P k y := by
  simpa only [stageRemaining, Finset.compl_eq_univ_sdiff] using
    CLChecks.stageFactor_subset_residual hP k y

/-- The output support of mixing is precisely the next unvisited register. -/
theorem stageRemaining_step (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F) :
    stageRemaining P k y \ P.factorOfPrefix k y = stageRemaining P (k + 1) y := by
  simpa only [stageRemaining, Finset.compl_eq_univ_sdiff] using
    CLChecks.residualRegister_step P univ k y

/-- Split the actual remaining register into its next factor and its continuation. -/
def stageSplit (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ) (k : ℕ) (y : ι → F) :
    (stageRemaining P k y → F) ≃ (Fin (Fintype.card (P.factorOfPrefix k y)) → F) ×
      ((↥(stageRemaining P k y \ P.factorOfPrefix k y)) → F) :=
  coordinateSplit _ _ (stageFactor_subset_remaining P hP k y)

/-- Full-carrier marginal error, retaining its actual adaptive prefix projector. -/
def prefixStageMarginalError (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : (y : ι → F) → (Fin (Fintype.card (P.factorOfPrefix k y)) → F) × A →
      Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜) : ℝ :=
  ∑ y, ∑ z, (Ξ.reg (ι → F)).stateSqNorm
    (prefixResidualOp P k y (∑ a, M y (z, a)) -
      prefixResidualOp P k y (registerReadout (stageSplit P hP k y)
        wZ (coordinateLinear (CLChecks.stageLinear P k y)) z))

/-- Full-carrier commutation error with the actual prefix left in place. -/
def prefixStageCommutatorError (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : (y : ι → F) → (Fin (Fintype.card (P.factorOfPrefix k y)) → F) × A →
      Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜)
    (w : (y : ι → F) → (Fin (Fintype.card (P.factorOfPrefix k y)) → F) →
      Matrix (Fin (Fintype.card (P.factorOfPrefix k y)) → F)
        (Fin (Fintype.card (P.factorOfPrefix k y)) → F) ℂ)
    (L : (y : ι → F) → (Fin (Fintype.card (P.factorOfPrefix k y)) → F) →ₗ[F]
      (Fin (Fintype.card (P.factorOfPrefix k y)) → F)) : ℝ :=
  ∑ y, ∑ p, ∑ z, (Ξ.reg (ι → F)).stateSqNorm
    (prefixResidualOp P k y (M y p) *
        prefixResidualOp P k y (registerReadout (stageSplit P hP k y) (w y) (L y) z) -
      prefixResidualOp P k y (registerReadout (stageSplit P hP k y) (w y) (L y) z) *
        prefixResidualOp P k y (M y p))

theorem prefixStageMarginalError_eq (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : (y : ι → F) → (Fin (Fintype.card (P.factorOfPrefix k y)) → F) × A →
      Matrix (stageRemaining P k y → F) _ 𝒜) :
    prefixStageMarginalError P hP k Ξ M = ∑ y, prefixWeight P k y *
      ambientMarginalError (P.factorOfPrefix k y) (stageRemaining P k y)
        (stageFactor_subset_remaining P hP k y) (CLChecks.stageLinear P k y) Ξ (M y) := by
  simp only [prefixStageMarginalError, prefixResidual_distance Ξ P hP,
    ambientMarginalError_eq, registerMarginalError, stageSplit, Finset.mul_sum]

theorem prefixStageCommutatorError_eq (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : (y : ι → F) → (Fin (Fintype.card (P.factorOfPrefix k y)) → F) × A →
      Matrix (stageRemaining P k y → F) _ 𝒜)
    (w : (y : ι → F) → (Fin (Fintype.card (P.factorOfPrefix k y)) → F) →
      Matrix (Fin (Fintype.card (P.factorOfPrefix k y)) → F) _ ℂ)
    (L : (y : ι → F) → (Fin (Fintype.card (P.factorOfPrefix k y)) → F) →ₗ[F]
      (Fin (Fintype.card (P.factorOfPrefix k y)) → F)) :
    prefixStageCommutatorError P hP k Ξ M w L = ∑ y, prefixWeight P k y *
      ambientCommutatorError (P.factorOfPrefix k y) (stageRemaining P k y)
        (stageFactor_subset_remaining P hP k y) Ξ (M y) (w y) (L y) := by
  simp only [prefixStageCommutatorError, prefixResidual_commutator Ξ P hP,
    ambientCommutatorError_eq, registerCommutatorError, stageSplit, Finset.mul_sum]

/-- **One adaptive extraction step.** The three errors are measured on the
original EPR-plus-auxiliary state. The theorem constructs the next residual
POVMs on the actual next unvisited coordinates; no prefix distribution,
support identification, or product-form conclusion is an input. -/
theorem exists_adaptive_prefix_mixing [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
    (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (M : (y : ι → F) → POVMIn ((Fin (Fintype.card (P.factorOfPrefix k y)) → F) × A)
      (Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜))
    (hM : ∀ y, IsPVMIn (M y).op)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hmarg : prefixStageMarginalError P hP k Ξ (fun y => (M y).op) ≤ ε)
    (hZ : prefixStageCommutatorError P hP k Ξ (fun y => (M y).op)
      (fun _ => wZ) (fun _ => LinearMap.id) ≤ ε)
    (hX : prefixStageCommutatorError P hP k Ξ (fun y => (M y).op)
      (fun _ => wX) (fun y => CL.lperp (coordinateLinear (CLChecks.stageLinear P k y))) ≤ ε) :
    ∃ Q : (y : ι → F) → (Fin (Fintype.card (P.factorOfPrefix k y)) → F) →
      POVMIn A (Matrix (↥(stageRemaining P k y \ P.factorOfPrefix k y) → F)
        (↥(stageRemaining P k y \ P.factorOfPrefix k y) → F) 𝒜),
      (∑ y, ∑ p : (Fin (Fintype.card (P.factorOfPrefix k y)) → F) × A,
        (Ξ.reg (ι → F)).stateSqNorm
          (prefixResidualOp P k y ((M y).op p) -
            prefixResidualOp P k y (regSplitHom (stageSplit P hP k y)
              (smulKron ((Q y p.1).op p.2)
                (synOf wZ (coordinateLinear (CLChecks.stageLinear P k y)) p.1))))) ≤
        56 * Real.sqrt ε := by
  rw [prefixStageMarginalError_eq] at hmarg
  rw [prefixStageCommutatorError_eq] at hZ hX
  obtain ⟨Q, hQ⟩ := exists_ambient_pauli_mixing (prefixWeight P k)
    (prefixWeight_nonneg P k) (sum_prefixWeight P k)
    (P.factorOfPrefix k) (stageRemaining P k) (stageFactor_subset_remaining P hP k)
    (CLChecks.stageLinear P k) Ξ hΞ M hM hε0 hε1 hmarg hZ hX
  refine ⟨Q, ?_⟩
  simpa only [prefixResidual_distance Ξ P hP, ← Finset.mul_sum, ambientOperator,
    ← map_sub, stateSqNorm_ambientOperator, stageSplit] using hQ

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.AuxiliarySamplingCorrect -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Bounded-source correctness of the full-register sampling program -/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryProgram
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping CL.Detyping.Program
open SourceCompiler (GuardInput inputIndex inputQ inputR inputDim inputLeft inputRight
  leftParts rightParts)

theorem marginal_query_size_le (R : ℕ) (hR : 1 ≤ R) (w : Player) (j : ℕ) (z : BitStr)
    (hj : Nat.size j ≤ R) (hz : z.length ≤ R) :
    esize (CL.Sampler.Query.marginal w j z) + 1 ≤ 32 * R := by
  have hw : esize w ≤ 3 := by cases w <;> decide
  have hjb := esize_nat_le j
  have hzb := esize_bitStr_le z
  change esize ((1 : ℕ),w,j,z,([] : BitStr)) + 1 ≤ _
  simp only [esize_prod]
  have hone : esize (1 : ℕ) = 5 := by decide
  have hnil : esize ([] : BitStr) = 1 := rfl
  rw [hone,hnil]
  omega

theorem size_cost_le {lam n : ℕ} (hl : 1 ≤ lam) (hn : 1 ≤ n) (b : ℕ)
    (hb : b ≤ 32 * (2^n)^lam) : (2^n)^lam * b^lam ≤ ansBound 5 lam n := by
  let u := lam*n
  have hlu : lam ≤ u := by dsimp [u]; nlinarith
  have hu : 1 ≤ u := hl.trans hlu
  have hR : (2^n)^lam = 2^u := by rw [← pow_mul]; congr 1; exact Nat.mul_comm _ _
  have hs : b ≤ 2^(5+u) := by simpa [hR,pow_add] using hb
  have he : u+(5+u)*lam ≤ (u+1)^5 := by
    have hc : 8 ≤ (u+1)^3 := by
      calc 8 = 2^3 := by norm_num
        _ ≤ (u+1)^3 := Nat.pow_le_pow_left (by omega) 3
    calc u+(5+u)*lam ≤ u+(5+u)*u := by gcongr
      _ ≤ 8*(u+1)^2 := by nlinarith
      _ ≤ (u+1)^3*(u+1)^2 := Nat.mul_le_mul_right _ hc
      _ = (u+1)^5 := by ring
  calc (2^n)^lam * b^lam ≤ 2^u * (2^(5+u))^lam := by rw [hR]; gcongr
    _ = 2^(u+(5+u)*lam) := by rw [← pow_mul,← pow_add]
    _ ≤ 2^((u+1)^5) := Nat.pow_le_pow_right (by decide) he

/-- A legal marginal query fits the same exponent-five clock as the source
decider. Its level enters through the length of its binary encoding. -/
theorem bounded_marginal_result {ℓ lam n : ℕ} (V : Verifier ℓ) (hV : V.IsBounded lam)
    (hn : 1 ≤ n) (w : Player) (j : ℕ) (z : BitStr) (hj : 1 ≤ j) (hjℓ : j ≤ ℓ)
    (hjR : Nat.size j ≤ (2^n)^lam) (hz : z.length = V.sampler.dim (2^n)) :
    clockedResult V.sampler.prog (encode (2^n,CL.Sampler.Query.marginal w j z)) (ansBound 5 lam n) =
      .cons (encode true) (encode (CL.toBits
        (((V.sampler.cl (2^n) w).truncate j).eval (CL.ofBits (V.sampler.dim (2^n)) z)))) := by
  have hn' := (two_le_exp_index_iff n).mpr hn
  have hs : z.length ≤ (2^n)^lam := hz ▸ (hV.1 (2^n) hn').1
  have hb := marginal_query_size_le ((2^n)^lam) (Nat.one_le_pow _ _ (by positivity)) w j z hjR hs
  obtain ⟨r,t,ht,hr⟩ := (hV.1 (2^n) hn').2.1 (encode (CL.Sampler.Query.marginal w j z))
  obtain ⟨tu,hu⟩ := V.sampler.runs_marginal (2^n) w j z hj hjℓ hz
  rw [ClockProgram.clockedResult_eq_iff]
  refine ⟨t,ht.trans (size_cost_le (by have := hV.two_le; omega) hn _ hb),?_⟩
  exact (hr.deterministic hu).1 ▸ hr

theorem samplingResult_marginal {ℓ lam n Q R : ℕ} (V : Verifier ℓ) (hV : V.IsBounded lam)
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hℓR : Nat.size ℓ ≤ (2^n)^lam)
    (hQ : V.sampler.dim (2^n) ≤ Q) (w : Bool) (y z : Fin Q → CL.𝔽₂) (a b : BitStr) :
    samplingResult 5 lam V.sampler.prog
      (ℓ,w,n,Q,R,V.sampler.dim (2^n),AnswerParser.pairBits (CL.toBits y) a,
        AnswerParser.pairBits (CL.toBits z) b) =
      .cons (encode true) (encode (CL.toBits ((V.sampler.cl (2^n) (Player.ofBool w)).eval
        (CL.pull (firstEmbedding hQ) z)))) := by
  rw [samplingResult,samplingCall_apply]
  simp only [inputIndex,inputDim,inputQ,inputRight,rightParts,comp_apply,pair_apply,fst_apply,snd_apply,
    DynamicParser.pairParts_apply,AnswerParser.pairParts_pairBits _ _ _ (CL.length_toBits _)]
  have he : ClockSimulation.reindexed (encode
      (n,CL.Sampler.Query.marginal (Player.ofBool w) ℓ
        ((CL.toBits z).take (V.sampler.dim (2^n))))) = encode
      (2^n,CL.Sampler.Query.marginal (Player.ofBool w) ℓ
        ((CL.toBits z).take (V.sampler.dim (2^n)))) := ClockSimulation.reindexed_cons n _
  have hi : ClockSimulation.indexReader (encode
      (n,CL.Sampler.Query.marginal (Player.ofBool w) ℓ
        ((CL.toBits z).take (V.sampler.dim (2^n))))) = n := readNat_encode n
  rw [he,hi,bounded_marginal_result V hV hn (Player.ofBool w) ℓ _ hℓ le_rfl hℓR
    (by simp [List.length_take,Nat.min_eq_left hQ]),ofBits_take_first hQ]
  simp only [CL.CLFun.truncate_self]

theorem samplingReady_vectors {s Q R ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hs : s ≤ Q)
    (hQ : 4 ≤ Q) (hR : 3*R ≤ Q) (n : ℕ) (w : Bool)
    (y z : Fin Q → CL.𝔽₂) (a b : BitStr) :
    SamplingReady (ℓ,w,n,Q,R,s,AnswerParser.pairBits (CL.toBits y) a,
      AnswerParser.pairBits (CL.toBits z) b) ↔
      a.length ≤ R ∧ b.length ≤ R ∧ SourceCompiler.InSource s (CL.toBits y) ∧ a = b := by
  simp only [SamplingReady,hℓ,hs,true_and,outerCheck_iff,pairLeft,pairRight,
    inputDim,inputQ,inputR,inputLeft,inputRight,leftParts,rightParts,
    comp_apply,pair_apply,fst_apply,snd_apply,DynamicParser.pairCheck_apply,
    DynamicParser.pairParts_apply,
    AnswerParser.pairParts_pairBits _ _ _ (CL.length_toBits _)]
  have hp (v : Fin Q → CL.𝔽₂) (c : BitStr) :
      decide (AnswerParser.pairValid Q R (AnswerParser.pairBits (CL.toBits v) c)) = true ↔
        c.length ≤ R := by
    rw [← AnswerParser.pairCheck_apply,AnswerParser.pairCheck_pairBits]
    simp
  rw [hp,hp]
  constructor
  · rintro ⟨_,ha,hb,rest⟩
    exact ⟨ha,hb,rest⟩
  · rintro ⟨ha,hb,rest⟩
    exact ⟨⟨AnswerParser.pairBits_lt_outer Q R hQ hR _ _ (CL.length_toBits _) ha,
      AnswerParser.pairBits_lt_outer Q R hQ hR _ _ (CL.length_toBits _) hb⟩,ha,hb,rest⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual program accepts precisely the full-Q sampling relation for the
same-depth padded source CL, on the original answer cutoff. No restriction is
placed on the Sample seed's spectator coordinates. -/
theorem samplingProg_depthFamily {ℓ lam n Q R : ℕ} (U : ClockedUniversalMachine)
    (V : Verifier ℓ) (hV : V.IsBounded lam) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hℓR : Nat.size ℓ ≤ (2^n)^lam) (hs : V.sampler.dim (2^n) ≤ Q)
    (hQ : 4 ≤ Q) (hR : 3*R ≤ Q) (w : Bool) (y z : Fin Q → CL.𝔽₂) (a b : BitStr) :
    (∃ t, (samplingProg 5 lam U V.sampler.prog).Runs
      (encode (ℓ,w,n,Q,R,V.sampler.dim (2^n),AnswerParser.pairBits (CL.toBits y) a,
        AnswerParser.pairBits (CL.toBits z) b)) (encode true) t) ↔
      a.length ≤ R ∧ b.length ≤ R ∧
      CLChecks.sampling (SourcePadding.depthFamily (firstEmbedding hs)
        (fun w => V.sampler.cl (2^n) (Player.ofBool w)) w) (y,a) (z,b) := by
  rw [samplingProg_accepts_iff]
  simp only [SamplingRawReady,readSamplingInput_encode,true_and]
  rw [samplingReady_vectors hℓ hs hQ hR,
    samplingResult_marginal V hV hn hℓ hℓR hs,samplingExpected_apply]
  simp only [inputDim,leftParts,inputQ,inputLeft,comp_apply,pair_apply,fst_apply,snd_apply,
    DynamicParser.pairParts_apply,
    AnswerParser.pairParts_pairBits _ _ _ (CL.length_toBits _),Data.cons.injEq,
    true_and,encode_injective.eq_iff]
  rw [CLChecks.sampling,SourcePadding.depthFamily_eval (firstEmbedding hs)
    (fun w => V.sampler.cl (2^n) (Player.ofBool w)) hℓ
    (fun w => (V.sampler.cl_exactlyOn (2^n) (Player.ofBool w)).supportedOn),
    SourcePadding.family,CL.CLFun.eval_embed]
  constructor
  · rintro ⟨⟨ha,hb,hy,hab⟩,he⟩
    exact ⟨ha,hb,(source_bits_iff hs y _).mp ⟨hy,he.symm⟩,hab⟩
  · rintro ⟨ha,hb,hy,hab⟩
    obtain ⟨hys,he⟩ := (source_bits_iff hs y _).mpr hy
    exact ⟨⟨ha,hb,hys,hab⟩,he.symm⟩

end MIPRE.Introspection.AuxiliaryProgram
end

end

/- MIPRE.Foundations.Introspection.SourcePaddingQueryProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Uniform programs for queries to a padded source

Source width is input data. The full register width is read from the prefix.
Source queries receive only the original prefix and vector coordinates;
their answers are extended to the full register. The first factor consumes
the unused suffix and all later factors leave it empty.
-/

noncomputable section
namespace MIPRE.Introspection.SourcePadding.Program
open Cost Cost.PolyTimeFun CL.Detyping.Program LowDegree.BinaryLinear AuxiliaryProgram

abbrev QContext := Unary × AuxiliarySource.Context

def sourceWidth : PolyTimeFun QContext Unary := fst
def fullWidth : PolyTimeFun QContext Unary := length.comp (AuxiliarySource.inputPrefix.comp snd)
def suffixWidth : PolyTimeFun QContext Unary := drop.comp (fullWidth.pair sourceWidth)

def sourceContext : PolyTimeFun QContext AuxiliarySource.Context :=
  (AuxiliarySource.budget.comp snd).pair ((AuxiliarySource.source.comp snd).pair
    ((AuxiliarySource.index.comp snd).pair ((AuxiliarySource.player.comp snd).pair
      ((AuxiliarySource.level.comp snd).pair
        (take.comp ((AuxiliarySource.inputPrefix.comp snd).pair sourceWidth))))))

theorem sourceContext_apply (s b : Unary) (S : Prog) (n : ℕ) (w : Bool) (j : ℕ) (u : BitStr) :
    sourceContext (s, b, S, n, w, j, u) = (b, S, n, w, j, u.take s.length) := rfl

def linear (U : ClockedUniversalMachine) : PolyTimeFun (BitStr × QContext) BitStr :=
  let input := take.comp (fst.pair (sourceWidth.comp snd))
  let output := (AuxiliarySource.linear U).comp (input.pair (sourceContext.comp snd))
  append.comp (output.pair (replicate.comp ((suffixWidth.comp snd).pair (const false))))

theorem linear_apply (U : ClockedUniversalMachine) (y : BitStr) (s : Unary)
    (ctx : AuxiliarySource.Context) :
    linear U (y, s, ctx) = AuxiliarySource.linear U
      (y.take s.length, sourceContext (s, ctx)) ++
      List.replicate ((AuxiliarySource.inputPrefix ctx).length - s.length) false := by
  simp [linear, suffixWidth, fullWidth, sourceWidth]

def factor (U : ClockedUniversalMachine) : PolyTimeFun QContext BitStr :=
  let first := SAT.ArrayProg.eqNat.comp ((AuxiliarySource.level.comp snd).pair (const 1))
  append.comp (((AuxiliarySource.factor U).comp sourceContext).pair
    (replicate.comp (suffixWidth.pair first)))

theorem factor_apply (U : ClockedUniversalMachine) (s : Unary) (ctx : AuxiliarySource.Context) :
    factor U (s, ctx) = AuxiliarySource.factor U (sourceContext (s, ctx)) ++
      List.replicate ((AuxiliarySource.inputPrefix ctx).length - s.length)
        (decide (AuxiliarySource.level ctx = 1)) := by
  simp [factor, suffixWidth, fullWidth, sourceWidth]

def matrix (U : ClockedUniversalMachine) : PolyTimeFun QContext (List BitStr) :=
  let columns := (mapWith (linear U)).comp
    ((identityBitsProg.comp fullWidth).pair (PolyTimeFun.id _))
  transposeBitsProg.comp (fullWidth.pair columns)

theorem toBits_pull_first {s Q : ℕ} (h : s ≤ Q) (x : Fin Q → CL.𝔽₂) :
    CL.toBits (CL.pull (firstEmbedding h) x) = (CL.toBits x).take s := by
  rw [← ofBits_take_first h x, CL.toBits_ofBits]
  simp [CL.length_toBits, Nat.min_eq_left h]

theorem linear_correct (U : ClockedUniversalMachine) {s Q : ℕ} (h : s ≤ Q)
    (ctx : AuxiliarySource.Context) (u y : Fin Q → CL.𝔽₂) (v : Fin s → CL.𝔽₂)
    (hu : AuxiliarySource.inputPrefix ctx = CL.toBits u)
    (hv : AuxiliarySource.linear U
      (CL.toBits (CL.pull (firstEmbedding h) y), sourceContext (unary s, ctx)) = CL.toBits v) :
    linear U (CL.toBits y, unary s, ctx) = CL.toBits (CL.push (firstEmbedding h) v) := by
  rw [linear_apply, length_unary, ← toBits_pull_first h, hv, hu, CL.length_toBits,
    toBits_push_first]

theorem indicatorBits_padding {s Q : ℕ} (h : s ≤ Q) (S : Finset (Fin s)) (first : Bool) :
    CL.indicatorBits (S.map (firstEmbedding h) ∪
      if first then (Finset.univ.map (firstEmbedding h))ᶜ else ∅) =
      CL.indicatorBits S ++ List.replicate (Q-s) first := by
  classical
  apply List.ext_getElem
  · simp only [CL.length_indicatorBits, List.length_append, List.length_replicate]
    omega
  · intro i hi hi'
    have hq : i < Q := by simpa using hi
    by_cases hs : i < s
    · have he : (⟨i, hq⟩ : Fin Q) = firstEmbedding h ⟨i, hs⟩ := rfl
      rw [List.getElem_append_left (by simpa using hs)]
      cases first <;> simp [CL.indicatorBits, he]
    · have hn : ¬ ∃ j, firstEmbedding h j = (⟨i, hq⟩ : Fin Q) := by
        rintro ⟨j, hj⟩
        have hjv := congrArg Fin.val hj
        change j.val = i at hjv
        exact hs (hjv ▸ j.isLt)
      rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hs)]
      cases first <;> simp [CL.indicatorBits]
      · exact fun j _ he => hn ⟨j, he⟩
      · exact Or.inr (fun j he => hn ⟨j, he⟩)

theorem factor_correct (U : ClockedUniversalMachine) {s Q ℓ : ℕ} (h : s ≤ Q)
    (L : Bool → CL.CLFun CL.𝔽₂ (Fin s) ℓ) (hℓ : 0 < ℓ) (w : Bool) (j : ℕ)
    (ctx : AuxiliarySource.Context) (u : Fin Q → CL.𝔽₂)
    (hu : AuxiliarySource.inputPrefix ctx = CL.toBits u)
    (hj : AuxiliarySource.level ctx = j + 1)
    (hf : AuxiliarySource.factor U (sourceContext (unary s, ctx)) =
      CL.indicatorBits ((L w).factorOfPrefix j (CL.pull (firstEmbedding h) u))) :
    factor U (unary s, ctx) = CL.indicatorBits
      ((depthFamily (firstEmbedding h) L w).factorOfPrefix j u) := by
  rw [factor_apply, length_unary, hf, hu, CL.length_toBits, hj,
    depthFamily_factorOfPrefix _ _ hℓ]
  simpa using (indicatorBits_padding h
    ((L w).factorOfPrefix j (CL.pull (firstEmbedding h) u)) (decide (j = 0))).symm

set_option backward.isDefEq.respectTransparency false in
theorem matrix_correct (U : ClockedUniversalMachine) (ctx : QContext) {Q : ℕ}
    (L : (Fin Q → CL.𝔽₂) →ₗ[CL.𝔽₂] (Fin Q → CL.𝔽₂))
    (hn : (AuxiliarySource.inputPrefix ctx.2).length = Q)
    (h : ∀ x : Fin Q → CL.𝔽₂, linear U (vectorBits x, ctx) = vectorBits (L x)) :
    matrix U ctx = matrixBits (LinearMap.toMatrix' L) := by
  change transposeBits (unary (AuxiliarySource.inputPrefix ctx.2).length).length
    ((identityBits (unary (AuxiliarySource.inputPrefix ctx.2).length).length).map
      (fun v => linear U (v, ctx))) = _
  simp only [length_unary]
  rw [hn, identityBits_eq_matrixBits]
  have hc : (matrixBits (1 : Matrix (Fin Q) (Fin Q) CL.𝔽₂)).map
      (fun v => linear U (v, ctx)) = matrixBits (LinearMap.toMatrix' L).transpose := by
    simp only [matrixBits, List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    simp only [Function.comp_apply]
    have hi : (1 : Matrix (Fin Q) (Fin Q) CL.𝔽₂) j = Pi.single j 1 := by
      funext i
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hi, h]
    congr 1
  rw [hc, transposeBits_matrixBits, Matrix.transpose_transpose]

/-- Read the source dimension with the already supplied source clock. -/
def dimension (U : ClockedUniversalMachine) : PolyTimeFun AuxiliarySource.Context ℕ :=
  let query := encoded.comp
    (AuxiliarySource.index.pair (const CL.Sampler.Query.dimension))
  readNat.comp (treeTail.comp ((ClockedQuery.run U).comp
    (AuxiliarySource.budget.pair (AuxiliarySource.source.pair query))))

theorem dimension_correct (U : ClockedUniversalMachine) (ctx : AuxiliarySource.Context) (s : ℕ)
    (h : clockedResult (AuxiliarySource.source ctx)
      (encode (AuxiliarySource.index ctx, CL.Sampler.Query.dimension))
      (AuxiliarySource.budget ctx).length = .cons (encode true) (encode s)) :
    dimension U ctx = s := by
  simp only [dimension, comp_apply, pair_apply, const_apply, encoded_apply, ClockedQuery.run_apply]
  rw [h, treeTail_cons, readNat_encode]

/-- Cap the dimension by the actual full prefix length before creating unary
data. Consequently arbitrary dimension-query results cannot cause large allocation. -/
def adapt (U : ClockedUniversalMachine) : PolyTimeFun AuxiliarySource.Context QContext :=
  (DynamicParser.boundedOffset.comp (AuxiliarySource.inputPrefix.pair (dimension U))).pair
    (PolyTimeFun.id _)

theorem adapt_correct (U : ClockedUniversalMachine) (ctx : AuxiliarySource.Context) (s : ℕ)
    (hs : s ≤ (AuxiliarySource.inputPrefix ctx).length) (hd : dimension U ctx = s) :
    adapt U ctx = (unary s, ctx) := by
  simp only [adapt, pair_apply, comp_apply, id_apply, hd, DynamicParser.boundedOffset_apply,
    Nat.min_eq_left hs]

/-- The original scan context is sufficient: width is queried at runtime. -/
def factorFromContext (U : ClockedUniversalMachine) : PolyTimeFun AuxiliarySource.Context BitStr :=
  (factor U).comp (adapt U)

def matrixFromContext (U : ClockedUniversalMachine) :
    PolyTimeFun AuxiliarySource.Context (List BitStr) := (matrix U).comp (adapt U)

theorem factorFromContext_correct (U : ClockedUniversalMachine)
    (ctx : AuxiliarySource.Context) (s : ℕ)
    (hs : s ≤ (AuxiliarySource.inputPrefix ctx).length) (hd : dimension U ctx = s) :
    factorFromContext U ctx = factor U (unary s, ctx) := by
  rw [factorFromContext, comp_apply, adapt_correct U ctx s hs hd]

theorem matrixFromContext_correct (U : ClockedUniversalMachine)
    (ctx : AuxiliarySource.Context) (s : ℕ)
    (hs : s ≤ (AuxiliarySource.inputPrefix ctx).length) (hd : dimension U ctx = s) :
    matrixFromContext U ctx = matrix U (unary s, ctx) := by
  rw [matrixFromContext, comp_apply, adapt_correct U ctx s hs hd]

end MIPRE.Introspection.SourcePadding.Program
end

end

/- MIPRE.Foundations.Introspection.AuxiliaryQuotientProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The executable coordinate-independent hiding comparison -/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryBits
open Cost Cost.PolyTimeFun LowDegree.BinaryLinear LowDegree.BinaryPolynomial

/-- Register mask, queried matrix, and the two full-register labels. -/
def quotient : PolyTimeFun (BitStr × List BitStr × BitStr × BitStr) Bool :=
  AuxiliaryDual.rowSpaceCheck.comp ((fst.comp snd).pair
    (mask.comp (fst.pair (xorBitsProg.comp (snd.comp snd)))))

theorem quotient_correct {n : ℕ} (S : Finset (Fin n)) (L : CL.RegLinear CL.𝔽₂ S)
    (x y : Fin n → CL.𝔽₂) :
    quotient (CL.indicatorBits S, matrixBits (LinearMap.toMatrix' L.toLinearMap),
      CL.toBits x, CL.toBits y) = true ↔
      AuxiliaryDual.registerDual L x = AuxiliaryDual.registerDual L y := by
  change AuxiliaryDual.rowSpaceCheck (matrixBits (LinearMap.toMatrix' L.toLinearMap),
    mask (CL.indicatorBits S, xorBits (CL.toBits x) (CL.toBits y))) = true ↔ _
  have hx : xorBits (CL.toBits x) (CL.toBits y) = CL.toBits (x + y) := xorBits_vectorBits _ _
  rw [hx, mask_correct, AuxiliaryDual.registerDual_eq_iff]
  have ha : x - y = x + y := by
    funext i
    exact CharTwo.sub_eq_add _ _
  rw [ha]
  change AuxiliaryDual.rowSpaceCheck (matrixBits (LinearMap.toMatrix' L.toLinearMap),
    vectorBits (CL.proj S (x + y))) = true ↔ _
  have hm : (LinearMap.toMatrix' L.toLinearMap).mulVecLin = L.toLinearMap :=
    Matrix.toLin'_toMatrix' L.toLinearMap
  rw [AuxiliaryDual.rowSpaceCheck_matrix, hm]

end MIPRE.Introspection.AuxiliaryBits
end

end

/- MIPRE.Foundations.Introspection.ConditionalNormalizerStepAux -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The next hiding step on an EPR seed with arbitrary auxiliaries

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the EPR seed beside an
arbitrary auxiliary state is the register model `Ξ.reg (ι → F)` of an arbitrary model `Ξ`, whose
players hold the matrices over `ι → F` with entries in `Ξ`'s algebras, and an honest register
operator `P`, a complex matrix, acts as `smulKron 1 P` for either player. The honest operators are
symmetric, so the mirror identity of the register model (`BipartiteModel.reg_mirror`) makes each of
them an exact mirror of itself, and the step is `hideCoarseOp_step_of_normalizer` in the register
model. Register families are embedded, with their coarse-grainings and conditional ideals, by
`fibSumIn_smulKron_one` and `conditionalIdeal_smulKron_one` (`ConditionalNormalizerStep.lean`).
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical

set_option linter.unusedSectionVars false

namespace Honest

variable {F ι A PauliAnswer : Type*}
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype PauliAnswer] {ℓ : ℕ}

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- Exact ideal mirrors persist with any bipartite auxiliary model. -/
theorem hideCoarseOp_registerState_mirror (P : CL.CLFun F ι ℓ) (k : ℕ)
    (h : P.SupportedOn univ) (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (i : Option (HideLabel F ι)) :
    (Ξ.reg (ι → F)).π ((Ξ.reg (ι → F)).πA (smulKron 1 (hideCoarseOp P k h i)))
        (Ξ.reg (ι → F)).ψ =
      (Ξ.reg (ι → F)).π ((Ξ.reg (ι → F)).πB (smulKron 1 (hideCoarseOp P k h i)))
        (Ξ.reg (ι → F)).ψ := by
  have he := Ξ.reg_mirror (hideCoarseOp P k h i)
  rwa [hideCoarseOp_transpose] at he

theorem hidingPrefixOp_registerState_mirror (P : CL.CLFun F ι ℓ) (k : ℕ)
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (y : Option (ι → F)) :
    (Ξ.reg (ι → F)).π ((Ξ.reg (ι → F)).πA (smulKron 1 (hidingPrefixOp P k y)))
        (Ξ.reg (ι → F)).ψ =
      (Ξ.reg (ι → F)).π ((Ξ.reg (ι → F)).πB (smulKron 1 (hidingPrefixOp P k y)))
        (Ξ.reg (ι → F)).ψ := by
  have he := Ξ.reg_mirror (hidingPrefixOp P k y)
  rwa [hidingPrefixOp_transpose] at he

/-- The next honest prefix commutes with the current coarse Hide measurement, both embedded in the
matrices over any algebra. -/
theorem hidingPrefixOp_aux_commute {R : Type*} [Ring R] [Algebra ℂ R] (P : CL.CLFun F ι ℓ)
    (k : ℕ) (h : P.SupportedOn univ) (y : Option (ι → F)) (i : Option (HideLabel F ι)) :
    Commute (smulKron (1 : R) (hidingPrefixOp P (k + 1) y)) (smulKron 1 (hideCoarseOp P k h i)) :=
  commute_smulKron_one (hidingPrefixOp_commute_coarse P k h (hideLabelCoarse P k) y i)

/-- The paired normalizer bound implies rigidity of the actual next coarse
Hide measurement on the full seed/auxiliary carrier. All ideal mirrors and
conditional product identities are supplied by the honest construction. -/
theorem hideCoarseOp_aux_step_of_normalizer [StarModule ℂ 𝒜] [PartialOrder ℬ]
    [StarOrderedRing ℬ] [StarProper ℬ] (P : CL.CLFun F ι ℓ) (k : ℕ)
    (hk : k + 1 < ℓ) (h : P.SupportedOn univ)
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (N : POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
    (hN : IsPVMIn N.op) {δ : ℝ}
    (hpaired : ∑ p, (Ξ.reg (ι → F)).snorm
      ((Ξ.reg (ι → F)).πB ((N.map (TypedEstimates.hidingNextLater P k)).op p) -
        (Ξ.reg (ι → F)).πB (conditionalIdeal (fun i => smulKron 1 (hideCoarseOp P k h i))
          (fun y => smulKron 1 (hidingPrefixOp P (k + 1) y))
          (TypedEstimates.hidingNextGuarded P k) p)) ^ 2 ≤ δ) :
    (∑ z, (Ξ.reg (ι → F)).xSqNorm (smulKron 1 (hideCoarseOp P (k + 1) h z))
      ((N.map (TypedEstimates.hidingCoarse P (k + 1))).op z)) ≤ δ :=
  hideCoarseOp_step_of_normalizer P k hk h (Ξ.reg (ι → F))
    (by rw [BipartiteModel.norm_reg_ψ, hΞ]) N hN
    (hideCoarseOp_registerState_mirror P k h Ξ) (hidingPrefixOp_registerState_mirror P (k + 1) Ξ)
    hpaired

end Honest

end MIPRE.Introspection

end
end

/- MIPRE.Foundations.Introspection.DecisionPreparation -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Preparing shared resources for the introspection decision kernel

The uniform program receives `cons (encode ((S,D),λ)) raw`. It generates the
single unary clock, exponential source index, canonical unary Pauli parameters
and binary register bounds. The raw decision input and source metadata are
retained verbatim. A fixed polynomial-time kernel then consumes these resources.
-/

noncomputable section
namespace MIPRE.Introspection.DecisionPreparation
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program SourceCompiler

abbrev Metadata := (Prog × Prog) × ℕ
abbrev Resources := Data × Data × Unary × ℕ × PauliSamplerParameters.Parameters × ℕ × ℕ
abbrev KernelInput := Data × Metadata × Unary × ℕ × PauliSamplerParameters.Parameters × ℕ × ℕ

def inputMetadata : PolyTimeFun Data Data := treeHead
def inputRaw : PolyTimeFun Data Data := treeTail
def inputLambda : PolyTimeFun Data ℕ := readNat.comp (treeTail.comp inputMetadata)
def inputIndex : PolyTimeFun Data ℕ := ClockSimulation.indexReader.comp inputRaw
def parameterInput : PolyTimeFun Data Data := encoded.comp (inputLambda.pair inputIndex)

/-- The output format, before any kernel-specific conversion. -/
def resources (c : ℕ) (z : Data) : Resources :=
  (inputRaw z, inputMetadata z, unary (ansBound 5 (inputLambda z) (inputIndex z)),
    2 ^ inputIndex z, PauliSamplerParameters.parameters c (inputLambda z) (inputIndex z),
    registerBits c (inputLambda z) (inputIndex z), originalBound (inputLambda z) (inputIndex z))

/-- The same prepared layout with canonically supplied source programs typed. -/
def kernelInput (c : ℕ) (M : Metadata) (x : Data) : KernelInput :=
  let n := ClockSimulation.indexReader x
  (x, M, unary (ansBound 5 M.2 n), 2 ^ n, PauliSamplerParameters.parameters c M.2 n,
    registerBits c M.2 n, originalBound M.2 n)

/-- Getters are total even on malformed output trees. Program metadata is
retained as data; its canonical sampler/decider projections are named below. -/
def raw : PolyTimeFun Data Data := treeHead
def rest : PolyTimeFun Data Data := treeTail
def metadata : PolyTimeFun Data Data := treeHead.comp rest
def resourceTail : PolyTimeFun Data Data := treeTail.comp rest
def budget : PolyTimeFun Data Unary := readUnary.comp (treeHead.comp resourceTail)

@[simp] theorem inputLambda_canonical (S D : Prog) (lam : ℕ) (x : Data) :
    inputLambda (.cons (encode ((S,D),lam)) x) = lam := by
  simp [inputLambda, inputMetadata, encode_prod, readNat_encode]

@[simp] theorem inputIndex_canonical (M : Data) (x : Data) :
    inputIndex (.cons M x) = ClockSimulation.indexReader x := rfl

theorem encode_kernelInput (c : ℕ) (M : Metadata) (x : Data) :
    encode (kernelInput c M x) = encode (resources c (.cons (encode M) x)) := by
  rcases M with ⟨⟨S,D⟩,lam⟩
  simp [kernelInput, resources, inputRaw, inputMetadata, inputLambda, encode_prod, readNat_encode]

/-- Append a subroutine result while retaining its entire input as context. -/
def appendRoute (arg : PolyTimeFun Data Data) : PolyTimeFun Data (Bool × Data) :=
  (const true).pair (ap₂ treePair arg (PolyTimeFun.id Data))

def appendStage (arg : PolyTimeFun Data Data) (p : Prog) : Prog :=
  routeOneCall (appendRoute arg) p treePair

theorem appendStage_closed (arg : PolyTimeFun Data Data) {p : Prog} (hp : p.WellScoped 1) :
    (appendStage arg p).WellScoped 1 := routeOneCall_closed _ hp _

theorem appendStage_runs (arg : PolyTimeFun Data Data) {p : Prog} (hp : p.WellScoped 1)
    (x r : Data) (t : ℕ) (hr : p.Runs (arg x) r t) :
    ∃ time, (appendStage arg p).Runs x (.cons x r) time :=
  routeOneCall_indirect (appendRoute arg) hp treePair x (arg x) x r t rfl hr

def clockStage : Prog := appendStage parameterInput (ClockArithmetic.uniformProg 5)
def indexStage : Prog := appendStage (inputRaw.comp treeHead) ClockSimulation.reindexProg
def pauliStage (c : ℕ) : Prog :=
  appendStage (parameterInput.comp (treeHead.comp treeHead)) (PauliSamplerParameters.prog c)
def boundsStage (c : ℕ) : Prog :=
  appendStage (parameterInput.comp (treeHead.comp (treeHead.comp treeHead))) (boundsProg c)

def origin : PolyTimeFun Data Data := treeHead.comp (treeHead.comp (treeHead.comp treeHead))
def preparedClock : PolyTimeFun Data Data := treeTail.comp (treeHead.comp (treeHead.comp treeHead))
def preparedIndex : PolyTimeFun Data Data := treeHead.comp (treeTail.comp (treeHead.comp treeHead))
def preparedParameters : PolyTimeFun Data Data := treeTail.comp treeHead

def finish : PolyTimeFun Data Data :=
  ap₂ treePair (inputRaw.comp origin) (ap₂ treePair (inputMetadata.comp origin)
    (ap₂ treePair preparedClock (ap₂ treePair preparedIndex
      (ap₂ treePair preparedParameters treeTail))))

/-- Sequence closed programs, retaining the ambient input discipline. -/
def sequence (p q : Prog) : Prog := .let_ p q

theorem sequence_closed {p q : Prog} (hp : p.WellScoped 1) (hq : q.WellScoped 1) :
    (sequence p q).WellScoped 1 := ⟨hp, hq.mono (by omega) _⟩

theorem sequence_runs {p q : Prog} (hq : q.WellScoped 1) {x y z : Data} {s t : ℕ}
    (hp : p.Runs x y s) (hr : q.Runs y z t) : (sequence p q).Runs x z (s+t+1) :=
  Eval.let_ hp (Eval.append_of_wellScoped hr hq _)

/-- The budget appears once in the program; all later stages only retain it. -/
def prog (c : ℕ) : Prog := sequence clockStage (sequence indexStage
  (sequence (pauliStage c) (sequence (boundsStage c) finish.code)))

theorem prog_closed (c : ℕ) : (prog c).WellScoped 1 :=
  sequence_closed (appendStage_closed _ (ClockArithmetic.uniformProg_closed 5))
    (sequence_closed (appendStage_closed _ ClockSimulation.reindexProg_closed)
      (sequence_closed (appendStage_closed _ (PauliSamplerParameters.prog_closed c))
        (sequence_closed (appendStage_closed _ (boundsProg_closed c)) finish.closed)))

def clockResult (z : Data) : Data := .cons z (.ofNat (ansBound 5 (inputLambda z) (inputIndex z)))
def indexResult (z : Data) : Data := .cons (clockResult z) (ClockSimulation.reindexed (inputRaw z))
def pauliResult (c : ℕ) (z : Data) : Data :=
  .cons (indexResult z) (encode (PauliSamplerParameters.parameters c (inputLambda z) (inputIndex z)))
def boundsResult (c : ℕ) (z : Data) : Data :=
  .cons (pauliResult c z) (encode (registerBits c (inputLambda z) (inputIndex z),
    originalBound (inputLambda z) (inputIndex z)))

set_option backward.isDefEq.respectTransparency false in
/-- Exact resource preparation is total for every input tree, including zero
parameters and malformed raw decision inputs. -/
theorem prog_runs (c : ℕ) (z : Data) :
    ∃ time, (prog c).Runs z (encode (resources c z)) time := by
  obtain ⟨t₁, _, h₁⟩ := ClockArithmetic.uniformProg_runs 5 (inputLambda z) (inputIndex z)
  obtain ⟨s₁, hs₁⟩ := appendStage_runs parameterInput (ClockArithmetic.uniformProg_closed 5)
    z _ t₁ h₁
  obtain ⟨t₂, h₂⟩ := ClockSimulation.reindexProg_runs (inputRaw z)
  obtain ⟨s₂, hs₂⟩ := appendStage_runs (inputRaw.comp treeHead) ClockSimulation.reindexProg_closed
    (.cons z (.ofNat (ansBound 5 (inputLambda z) (inputIndex z)))) _ t₂ h₂
  obtain ⟨t₃, h₃⟩ := PauliSamplerParameters.prog_runs c (inputLambda z) (inputIndex z)
  obtain ⟨s₃, hs₃⟩ := appendStage_runs (parameterInput.comp (treeHead.comp treeHead))
    (PauliSamplerParameters.prog_closed c) (indexResult z) _ t₃ h₃
  obtain ⟨t₄, h₄⟩ := boundsProg_runs c (inputLambda z) (inputIndex z)
  obtain ⟨s₄, hs₄⟩ := appendStage_runs (parameterInput.comp (treeHead.comp (treeHead.comp treeHead)))
    (boundsProg_closed c) (pauliResult c z) _ t₄ h₄
  obtain ⟨s₅, _, hs₅⟩ := finish.computes (.cons (.cons (.cons (.cons z
    (.ofNat (ansBound 5 (inputLambda z) (inputIndex z)))) (ClockSimulation.reindexed (inputRaw z)))
      (encode (PauliSamplerParameters.parameters c (inputLambda z) (inputIndex z))))
        (encode (registerBits c (inputLambda z) (inputIndex z),
          originalBound (inputLambda z) (inputIndex z))))
  have hout : finish (.cons (.cons (.cons (.cons z
    (.ofNat (ansBound 5 (inputLambda z) (inputIndex z)))) (ClockSimulation.reindexed (inputRaw z)))
      (encode (PauliSamplerParameters.parameters c (inputLambda z) (inputIndex z))))
        (encode (registerBits c (inputLambda z) (inputIndex z),
          originalBound (inputLambda z) (inputIndex z)))) = encode (resources c z) := by
    simp [finish, origin, preparedClock, preparedIndex, preparedParameters,
      ClockSimulation.reindexed, inputIndex, resources, encode_prod, encode_unary]
  rw [hout] at hs₅
  exact ⟨_, sequence_runs (sequence_closed (appendStage_closed _ ClockSimulation.reindexProg_closed)
    (sequence_closed (appendStage_closed _ (PauliSamplerParameters.prog_closed c))
      (sequence_closed (appendStage_closed _ (boundsProg_closed c)) finish.closed))) hs₁
      (sequence_runs (sequence_closed (appendStage_closed _ (PauliSamplerParameters.prog_closed c))
        (sequence_closed (appendStage_closed _ (boundsProg_closed c)) finish.closed)) hs₂
        (sequence_runs (sequence_closed (appendStage_closed _ (boundsProg_closed c)) finish.closed) hs₃
          (sequence_runs finish.closed hs₄ hs₅)))⟩

def kernelProg (c : ℕ) (kernel : PolyTimeFun KernelInput Bool) : Prog :=
  sequence (prog c) kernel.code

theorem kernelProg_closed (c : ℕ) (kernel : PolyTimeFun KernelInput Bool) :
    (kernelProg c kernel).WellScoped 1 := sequence_closed (prog_closed c) kernel.closed

theorem kernelProg_runs (c : ℕ) (kernel : PolyTimeFun KernelInput Bool) (M : Metadata) (x : Data) :
    ∃ time, (kernelProg c kernel).Runs (.cons (encode M) x)
      (encode (kernel (kernelInput c M x))) time := by
  obtain ⟨s, hs⟩ := prog_runs c (.cons (encode M) x)
  rw [← encode_kernelInput] at hs
  obtain ⟨t, _, ht⟩ := kernel.computes (kernelInput c M x)
  exact ⟨_, sequence_runs kernel.closed hs ht⟩

/-- The compiler specializes only the binary source metadata. -/
def compiler (c : ℕ) (kernel : PolyTimeFun KernelInput Bool) : PolyTimeFun Metadata Prog :=
  (smn Metadata).comp ((const (kernelProg c kernel)).pair (PolyTimeFun.id Metadata))

@[simp] theorem compiler_apply (c : ℕ) (kernel : PolyTimeFun KernelInput Bool) (M : Metadata) :
    compiler c kernel M = hardcode (kernelProg c kernel) (encode M) := rfl

theorem compiler_closed (c : ℕ) (kernel : PolyTimeFun KernelInput Bool) (M : Metadata) :
    (compiler c kernel M).WellScoped 1 := hardcode_wellScoped (kernelProg_closed c kernel) _

theorem compiler_runs (c : ℕ) (kernel : PolyTimeFun KernelInput Bool) (M : Metadata) (x : Data) :
    ∃ time, (compiler c kernel M).Runs x
      (encode (kernel (kernelInput c M x))) time := by
  obtain ⟨t, ht⟩ := kernelProg_runs c kernel M x
  exact ⟨_, hardcode_time (kernelProg_closed c kernel) ht⟩

end MIPRE.Introspection.DecisionPreparation

end
end

/- MIPRE.Foundations.Introspection.AuxiliaryRegisterProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Executable adaptive register masks from legal source queries -/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryScan
open Cost Cost.PolyTimeFun CLChecks

def unionMask : PolyTimeFun (BitStr × BitStr) BitStr :=
  (map (ite fst (const true) snd)).comp zip

theorem unionMask_correct {n : ℕ} (S T : Finset (Fin n)) :
    unionMask (CL.indicatorBits S, CL.indicatorBits T) = CL.indicatorBits (S ∪ T) := by
  change ((CL.indicatorBits S).zip (CL.indicatorBits T)).map
    (fun p => if p.1 then true else p.2) = _
  apply List.ext_getElem
  · simp [CL.indicatorBits]
  · intro i hi hj
    simp only [CL.indicatorBits, List.getElem_map, List.getElem_zip, List.getElem_ofFn]
    simp only [Finset.mem_union]
    by_cases h : (⟨i, by simpa [CL.indicatorBits] using hj⟩ : Fin n) ∈ S <;> simp [h]

def factorAt (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (k : ℕ) : PolyTimeFun Input BitStr :=
  ite (fst.comp (program f m k))
    (f.comp ((nextContext k).comp ((PolyTimeFun.id _).pair (program f m k))))
    (zeros.comp snd)

def registers (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) : ℕ → PolyTimeFun Input BitStr
  | 0 => zeros.comp snd
  | k + 1 => unionMask.comp ((registers f m k).pair (factorAt f m k))

theorem factorAt_correct (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (ctx : AuxiliarySource.Context)
    {n ℓ : ℕ} {P : CL.CLFun CL.𝔽₂ (Fin n) ℓ} {T : Finset (Fin n)} (hP : P.SupportedOn T)
    (y : Fin n → CL.𝔽₂) (k : ℕ) (hq : ∀ j ≤ k, QueriesCorrectAt f m ctx P j)
    (ha : ∃ x, (P.truncate k).eval x = P.outputPrefix k y) :
    factorAt f m k (ctx, CL.toBits y) = CL.indicatorBits (P.factorOfPrefix k y) := by
  have hp := program_complete f m ctx hP y k (fun j hj => hq j (by omega)) ha
  obtain ⟨x, he, hx⟩ := program_sound f m ctx hP y k (fun j hj => hq j (by omega)) hp
  have hf := (hq k le_rfl _ ⟨x, hx⟩).1
  rw [factorOfPrefix_outputPrefix hP] at hf
  simp only [factorAt, PolyTimeFun.ite_apply, comp_apply, pair_apply, id_apply, he, fst_apply, if_true]
  exact hf

theorem registers_correct (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (ctx : AuxiliarySource.Context)
    {n ℓ : ℕ} {P : CL.CLFun CL.𝔽₂ (Fin n) ℓ} {T : Finset (Fin n)} (hP : P.SupportedOn T)
    (y : Fin n → CL.𝔽₂) (k : ℕ) (hq : ∀ j < k, QueriesCorrectAt f m ctx P j)
    (ha : ∃ x, (P.truncate (k - 1)).eval x = P.outputPrefix (k - 1) y) :
    registers f m k (ctx, CL.toBits y) = CL.indicatorBits (prefixRegister P k y) := by
  induction k with
  | zero =>
    change zeros (CL.toBits y) = CL.indicatorBits (prefixRegister P 0 y)
    rw [zeros_toBits]
    cases P <;> simp [CL.toBits, CL.indicatorBits, prefixRegister]
  | succ k ih =>
    have ha' : ∃ x, (P.truncate k).eval x = P.outputPrefix k y := by simpa using ha
    have he : ∃ x, (P.truncate (k - 1)).eval x = P.outputPrefix (k - 1) y := by
      obtain ⟨x, hx⟩ := ha'
      exact ⟨x, earlier_attained hP (by omega) y x hx⟩
    change unionMask (registers f m k (ctx, CL.toBits y), factorAt f m k (ctx, CL.toBits y)) = _
    rw [ih (fun j hj => hq j (by omega)) he,
      factorAt_correct f m ctx hP y k (fun j hj => hq j (by omega)) ha',
      unionMask_correct, prefixRegister_step]

end MIPRE.Introspection.AuxiliaryScan
end

end

/- MIPRE.Foundations.Introspection.AuxiliaryHidingCoreProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Executable comparisons for an interior hiding edge

The caller supplies the two extracted prefixes, the two raw triples, the
visited-register masks, and the queried next-factor matrix. This core performs
the four exact comparisons. The prefix scan separately certifies those inputs.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryHiding
open Cost Cost.PolyTimeFun LowDegree.BinaryLinear
open AuxiliaryProgram (andCheck andCheck_iff equal equal_iff toBits_injective)

abbrev Triple := BitStr × BitStr × BitStr
abbrev CoreInput := (BitStr × BitStr) × (Triple × Triple) ×
  (BitStr × BitStr × BitStr × List BitStr)

def prefixes : PolyTimeFun CoreInput (BitStr × BitStr) := fst
def answers : PolyTimeFun CoreInput (Triple × Triple) := fst.comp snd
def masks : PolyTimeFun CoreInput (BitStr × BitStr × BitStr × List BitStr) := snd.comp snd
def leftDual : PolyTimeFun CoreInput BitStr := fst.comp (snd.comp (fst.comp answers))
def rightDual : PolyTimeFun CoreInput BitStr := fst.comp (snd.comp (snd.comp answers))
def leftTail : PolyTimeFun CoreInput BitStr := snd.comp (snd.comp (fst.comp answers))
def rightTail : PolyTimeFun CoreInput BitStr := snd.comp (snd.comp (snd.comp answers))
def visited : PolyTimeFun CoreInput BitStr := fst.comp masks
def remaining : PolyTimeFun CoreInput BitStr := AuxiliaryBits.complement.comp (fst.comp (snd.comp masks))
def fresh : PolyTimeFun CoreInput BitStr := fst.comp (snd.comp (snd.comp masks))
def nextMatrix : PolyTimeFun CoreInput (List BitStr) := snd.comp (snd.comp (snd.comp masks))

def core : PolyTimeFun CoreInput Bool :=
  andCheck (equal (fst.comp prefixes) (snd.comp prefixes)) <|
    andCheck (equal (AuxiliaryBits.mask.comp (visited.pair leftDual))
      (AuxiliaryBits.mask.comp (visited.pair rightDual))) <|
    andCheck (equal (AuxiliaryBits.mask.comp (remaining.pair leftTail))
      (AuxiliaryBits.mask.comp (remaining.pair rightTail))) <|
      AuxiliaryBits.quotient.comp (fresh.pair (nextMatrix.pair (rightDual.pair leftTail)))

theorem core_correct {n ℓ : ℕ} (P : CL.CLFun CL.𝔽₂ (Fin n) ℓ) (k : ℕ)
    (y yp x z zp t : Fin n → CL.𝔽₂) :
    core ((CL.toBits (P.outputPrefix k y), CL.toBits (P.outputPrefix k z)),
      ((CL.toBits y, CL.toBits yp, CL.toBits x), (CL.toBits z, CL.toBits zp, CL.toBits t)),
      (CL.indicatorBits (CLChecks.prefixRegister P (k + 1) z),
       CL.indicatorBits (CLChecks.prefixRegister P (k + 2) z),
       CL.indicatorBits (P.factorOfPrefix (k + 1) z),
       matrixBits (LinearMap.toMatrix' (P.mapOfPrefix (k + 1) z)))) = true ↔
      AuxiliaryQuotient.hidingNext P k (y, yp, x) (z, zp, t) := by
  simp only [core, andCheck_iff, equal_iff, comp_apply, pair_apply, fst_apply, snd_apply,
    prefixes, answers, masks, visited, remaining, fresh, nextMatrix,
    leftDual, rightDual, leftTail, rightTail]
  rw [← CLChecks.stageLinear_toLinearMap P (k + 1) z, AuxiliaryBits.quotient_correct]
  simp only [AuxiliaryBits.complement_correct, AuxiliaryBits.mask_correct, toBits_injective.eq_iff]
  rfl

end MIPRE.Introspection.AuxiliaryHiding
end

end

/- MIPRE.Foundations.Introspection.AuxiliarySourceBudget -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The common source clock covers legal factor and linear queries -/

noncomputable section
namespace MIPRE.Introspection.AuxiliarySource
open Cost CL.Detyping

theorem linear_query_size_le (R : ℕ) (hR : 1 ≤ R) (w : Player) (j : ℕ) (u y : BitStr)
    (hj : Nat.size j ≤ R) (hu : u.length ≤ R) (hy : y.length ≤ R) :
    esize (CL.Sampler.Query.linear w j u y) + 1 ≤ 64 * R := by
  have hw : esize w ≤ 3 := by cases w <;> decide
  have hjb := esize_nat_le j
  have hub := esize_bitStr_le u
  have hyb := esize_bitStr_le y
  change esize ((2 : ℕ), w, j, u, y) + 1 ≤ _
  simp only [esize_prod]
  have htwo : esize (2 : ℕ) = 7 := by decide
  rw [htwo]
  omega

theorem factor_query_size_le (R : ℕ) (hR : 1 ≤ R) (w : Player) (j : ℕ) (u : BitStr)
    (hj : Nat.size j ≤ R) (hu : u.length ≤ R) :
    esize (CL.Sampler.Query.factor w j u) + 1 ≤ 64 * R := by
  have hw : esize w ≤ 3 := by cases w <;> decide
  have hjb := esize_nat_le j
  have hub := esize_bitStr_le u
  change esize ((3 : ℕ), w, j, u, ([] : BitStr)) + 1 ≤ _
  simp only [esize_prod]
  have hthree : esize (3 : ℕ) = 9 := by decide
  have hnil : esize ([] : BitStr) = 1 := rfl
  rw [hthree, hnil]
  omega

theorem query_cost_le {lam n : ℕ} (hl : 1 ≤ lam) (hn : 1 ≤ n) (b : ℕ)
    (hb : b ≤ 64 * (2 ^ n) ^ lam) : (2 ^ n) ^ lam * b ^ lam ≤ ansBound 5 lam n := by
  let u := lam * n
  have hlu : lam ≤ u := by dsimp [u]; nlinarith
  have hu : 1 ≤ u := hl.trans hlu
  have hR : (2 ^ n) ^ lam = 2 ^ u := by rw [← pow_mul]; congr 1; exact Nat.mul_comm _ _
  have hs : b ≤ 2 ^ (6 + u) := by simpa [hR, pow_add] using hb
  have he : u + (6 + u) * lam ≤ (u + 1) ^ 5 := by
    have hc : 8 ≤ (u + 1) ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ (u + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc u + (6 + u) * lam ≤ u + (6 + u) * u := by gcongr
      _ ≤ 8 * (u + 1) ^ 2 := by nlinarith
      _ ≤ (u + 1) ^ 3 * (u + 1) ^ 2 := Nat.mul_le_mul_right _ hc
      _ = (u + 1) ^ 5 := by ring
  calc (2 ^ n) ^ lam * b ^ lam ≤ 2 ^ u * (2 ^ (6 + u)) ^ lam := by rw [hR]; gcongr
    _ = 2 ^ (u + (6 + u) * lam) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ ((u + 1) ^ 5) := Nat.pow_le_pow_right (by decide) he

theorem bounded_query_result {ℓ lam n : ℕ} (V : Verifier ℓ) (hV : V.IsBounded lam)
    (hn : 1 ≤ n) (q : CL.Sampler.Query) (result : Data)
    (hq : esize q + 1 ≤ 64 * (2 ^ n) ^ lam)
    (hr : ∃ t, V.sampler.prog.Runs (encode (2 ^ n, q)) result t) :
    clockedResult V.sampler.prog (encode (2 ^ n, q)) (ansBound 5 lam n) =
      .cons (encode true) result := by
  obtain ⟨r, t, ht, hr'⟩ := (hV.1 (2 ^ n) ((two_le_exp_index_iff n).mpr hn)).2.1 (encode q)
  obtain ⟨tu, hu⟩ := hr
  rw [ClockProgram.clockedResult_eq_iff]
  exact ⟨t, ht.trans (query_cost_le (by have := hV.two_le; omega) hn _ hq),
    (hr'.deterministic hu).1 ▸ hr'⟩

theorem bounded_linear_result {ℓ lam n : ℕ} (V : Verifier ℓ) (hV : V.IsBounded lam)
    (hn : 1 ≤ n) (w : Player) (j : ℕ) (u y : BitStr) (hj : 1 ≤ j) (hjℓ : j ≤ ℓ)
    (hjR : Nat.size j ≤ (2 ^ n) ^ lam)
    (hu : ∃ x, u = CL.toBits (((V.sampler.cl (2 ^ n) w).truncate (j - 1)).eval x))
    (hy : y.length = V.sampler.dim (2 ^ n)) :
    clockedResult V.sampler.prog (encode (2 ^ n, CL.Sampler.Query.linear w j u y))
      (ansBound 5 lam n) = .cons (encode true) (encode (CL.toBits
        ((V.sampler.cl (2 ^ n) w).mapOfPrefix (j - 1)
          (CL.ofBits (V.sampler.dim (2 ^ n)) u) (CL.ofBits (V.sampler.dim (2 ^ n)) y)))) := by
  have hs := (hV.1 (2 ^ n) ((two_le_exp_index_iff n).mpr hn)).1
  have hul : u.length = V.sampler.dim (2 ^ n) := by
    obtain ⟨x, rfl⟩ := hu
    exact CL.length_toBits _
  apply bounded_query_result V hV hn
  · exact linear_query_size_le _ (Nat.one_le_pow _ _ (by positivity)) w j u y hjR (hul ▸ hs) (hy ▸ hs)
  · exact V.sampler.runs_linear _ w j u y hj hjℓ hu hy

theorem bounded_factor_result {ℓ lam n : ℕ} (V : Verifier ℓ) (hV : V.IsBounded lam)
    (hn : 1 ≤ n) (w : Player) (j : ℕ) (u : BitStr) (hj : 1 ≤ j) (hjℓ : j ≤ ℓ)
    (hjR : Nat.size j ≤ (2 ^ n) ^ lam)
    (hu : ∃ x, u = CL.toBits (((V.sampler.cl (2 ^ n) w).truncate (j - 1)).eval x)) :
    clockedResult V.sampler.prog (encode (2 ^ n, CL.Sampler.Query.factor w j u))
      (ansBound 5 lam n) = .cons (encode true) (encode (CL.indicatorBits
        ((V.sampler.cl (2 ^ n) w).factorOfPrefix (j - 1)
          (CL.ofBits (V.sampler.dim (2 ^ n)) u)))) := by
  have hs := (hV.1 (2 ^ n) ((two_le_exp_index_iff n).mpr hn)).1
  have hul : u.length = V.sampler.dim (2 ^ n) := by
    obtain ⟨x, rfl⟩ := hu
    exact CL.length_toBits _
  apply bounded_query_result V hV hn
  · exact factor_query_size_le _ (Nat.one_le_pow _ _ (by positivity)) w j u hjR (hul ▸ hs)
  · exact V.sampler.runs_factor _ w j u hj hjℓ hu

end MIPRE.Introspection.AuxiliarySource
end

end

/- MIPRE.Foundations.Introspection.AdaptiveZFactor -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The actual adaptive computational readout

Reading a seed and retaining its CL prefix and selected next coordinates is
exactly the prefix projector tensored with the next local Z measurement.
The outcome type remembers the prefix, so the selected register can vary.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the readouts are register
operators over `ℂ`, and their relabelling identities (`registerOp_readout_fst`,
`registerOp_readout_pair`) are unchanged. They enter the first player's algebra `Matrix I I 𝒜` as
`smulKron 1`, so the factorizations through a register split (`registerReadout_wZ`) and through the
prefix reinsertion `prefixResidualOp` (`prefixResidualOp_readout`, `adaptiveZ_readout_factor`) are
identities of block matrices over any algebra `𝒜`. The one step they share: `X ⊗ (P ⊗ N)`, read
along `e : I ≃ J × R`, is `regSplitHom e` applied to the block matrix `(X ⊗ N) ⊗ P`.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Weyl Classical
open scoped Kronecker
set_option linter.unusedSectionVars false

section Readout

variable {I J R C : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

theorem registerOp_readout_fst (e : I ≃ J × R) (f : J → C) (c : C) :
    registerOp e (readout f c ⊗ₖ (1 : Matrix R R ℂ)) =
      readout (fun i => f (e i).1) c := by
  ext i j
  simp only [registerOp_apply, Matrix.kroneckerMap_apply, readout,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp
  · have he : ¬ ((e i).1 = (e j).1 ∧ (e i).2 = (e j).2) := by
      intro h
      exact hij (e.injective (Prod.ext h.1 h.2))
    rcases not_and_or.mp he with he | he <;> simp [hij, he]

theorem registerOp_readout_pair (e : I ≃ J × R)
    (f : J → C) (c : C) {D : Type*} [Fintype D] [DecidableEq D]
    (g : R → D) (d : D) :
    registerOp e (readout f c ⊗ₖ readout g d) =
      readout (fun i => (f (e i).1, g (e i).2)) (c, d) := by
  ext i j
  simp only [registerOp_apply, Matrix.kroneckerMap_apply, readout,
    Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst j
    by_cases hf : f (e i).1 = c <;> by_cases hg : g (e i).2 = d <;> simp [hf, hg]
  · have he : ¬ ((e i).1 = (e j).1 ∧ (e i).2 = (e j).2) := by
      intro h
      exact hij (e.injective (Prod.ext h.1 h.2))
    rcases not_and_or.mp he with he | he <;> simp [hij, he]

/-- A register operator `P ⊗ N`, read along `e : I ≃ J × R` and tensored with `X`, is the block
matrix `(X ⊗ N) ⊗ P` over `J` of block matrices over `R`, read along the split. -/
private theorem smulKron_registerOp_kron {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
    (e : I ≃ J × R) (X : 𝒜) (P : Matrix J J ℂ) (N : Matrix R R ℂ) :
    smulKron X (registerOp e (P ⊗ₖ N)) = regSplitHom e (smulKron (smulKron X N) P) := by
  ext i i'
  simp only [smulKron_apply, registerOp_apply, regSplitHom_apply, kroneckerMap_apply, mul_smul,
    Matrix.smul_apply]

end Readout

variable {ι F : Type*} [Fintype ι] [DecidableEq ι]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {ℓ : ℕ}
variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]

/-- The Z readout of a linear map on the selected coordinates of a register is the readout of the
map on those coordinates, as a register operator. -/
theorem registerReadout_wZ {I R : Type*} [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R] {n : ℕ}
    (e : I ≃ (Fin n → F) × R) (L : (Fin n → F) →ₗ[F] (Fin n → F))
    (z : Fin n → F) :
    (registerReadout e wZ L z : Matrix I I 𝒜) = smulKron 1 (readout (fun i => L (e i).1) z) := by
  rw [registerReadout, ← readout_eq_synOf, ← registerOp_readout_fst e (⇑L) z,
    smulKron_registerOp_kron, smulKron_one_one]

/-- A register readout reinserted behind its prefix projector is the joint readout of the prefix
and of the residual label. -/
theorem prefixResidualOp_readout (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F) {C : Type*} [Fintype C] [DecidableEq C]
    (g : (stageRemaining P k y → F) → C) (z : C) :
    prefixResidualOp P k y (smulKron (1 : 𝒜) (readout g z)) =
      smulKron 1 (readout (fun x => ((P.truncate k).eval x,
        g (ambientSplit (CLChecks.prefixRegister P k y) x).2)) (y, z)) := by
  have hp x : (P.truncate k).eval x = y ↔
      (P.truncate k).eval (Honest.insertRegister (CLChecks.prefixRegister P k y)
        (ambientSplit (CLChecks.prefixRegister P k y) x).1) = y := by
    rw [Honest.insertRegister_ambientSplit]
    exact CLChecks.truncate_fibre_proj hP k y x
  rw [prefixResidualOp, ← smulKron_registerOp_kron, Honest.prefixProjector,
    registerOp_readout_pair]
  congr 1
  ext i j
  simp only [readout, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    exact if_congr (and_congr (hp i).symm Iff.rfl) rfl rfl
  · simp [hij]

/-- The actual seed coarse-graining keeps the CL prefix and its selected next register. -/
def adaptiveZOutcome (P : CL.CLFun F ι ℓ) (k : ℕ) (x : ι → F) :
    (y : ι → F) × (Fin (Fintype.card (P.factorOfPrefix k y)) → F) :=
  ⟨(P.truncate k).eval x, coordinateRestrict (P.factorOfPrefix k ((P.truncate k).eval x)) x⟩

/-- Exact factorization of the actual adaptive Z readout, including zero-weight prefixes. -/
theorem adaptiveZ_readout_factor (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F) (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) :
    smulKron (1 : 𝒜) (readout (adaptiveZOutcome P k) ⟨y, z⟩) =
      prefixResidualOp P k y (registerReadout (stageSplit P hP k y) wZ LinearMap.id z) := by
  rw [registerReadout_wZ, prefixResidualOp_readout P hP]
  congr 1
  ext x x'
  simp only [readout, Matrix.diagonal_apply]
  by_cases hxx : x = x'
  · subst x'
    simp only [ite_true]
    apply if_congr _ rfl rfl
    by_cases hy : (P.truncate k).eval x = y
    · subst y
      simp only [adaptiveZOutcome, Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq]
      rfl
    · have hn : adaptiveZOutcome P k x ≠ ⟨y, z⟩ := by
        intro he
        exact hy (congrArg Sigma.fst he)
      simp [hn, hy]
  · simp [hxx]

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.AuxiliaryHidingBoundaryProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Executable boundary edges of the hiding chain

The first edge compares the initial dual quotient and untouched tail. The
last edge scans both reported prefixes, then compares those prefixes and the
full dual answers. Query functions are parameters so the same programs use
the proved padded-source interface.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryBoundary
open Cost Cost.PolyTimeFun LowDegree.BinaryLinear AuxiliaryProgram CLChecks

abbrev FirstInput := AuxiliarySource.Context × BitStr × (BitStr × BitStr × BitStr)

def firstContext : PolyTimeFun FirstInput AuxiliarySource.Context :=
  let ctx := fst
  let zero := AuxiliaryScan.zeros.comp (fst.comp snd)
  (AuxiliarySource.budget.comp ctx).pair ((AuxiliarySource.source.comp ctx).pair
    ((AuxiliarySource.index.comp ctx).pair ((AuxiliarySource.player.comp ctx).pair
      ((const 1).pair zero))))

theorem firstContext_apply (ctx : AuxiliarySource.Context) (x a b c : BitStr) :
    firstContext (ctx, x, a, b, c) =
      AuxiliaryScan.contextAt ctx 1 (AuxiliaryScan.zeros x) := rfl

def first (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) : PolyTimeFun FirstInput Bool :=
  let mask := f.comp firstContext
  let mat := m.comp firstContext
  let x := fst.comp snd
  let dual := fst.comp (snd.comp (snd.comp snd))
  let tail := snd.comp (snd.comp (snd.comp snd))
  let comparison := AuxiliaryBits.quotient.comp (mask.pair (mat.pair (dual.pair x)))
  let keep := AuxiliaryBits.complement.comp mask
  andCheck comparison (equal (AuxiliaryBits.mask.comp (keep.pair x))
    (AuxiliaryBits.mask.comp (keep.pair tail)))

theorem first_correct (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (ctx : AuxiliarySource.Context)
    {n ℓ : ℕ} (P : CL.CLFun CL.𝔽₂ (Fin n) ℓ)
    (x a b c : Fin n → CL.𝔽₂)
    (hf : f (AuxiliaryScan.contextAt ctx 1 (CL.toBits (0 : Fin n → CL.𝔽₂))) =
      CL.indicatorBits (P.factorOfPrefix 0 0))
    (hm : m (AuxiliaryScan.contextAt ctx 1 (CL.toBits (0 : Fin n → CL.𝔽₂))) =
      matrixBits (LinearMap.toMatrix' (P.mapOfPrefix 0 0))) :
    first f m (ctx, CL.toBits x, CL.toBits a, CL.toBits b, CL.toBits c) = true ↔
      AuxiliaryQuotient.hidingPauli P x (a, b, c) := by
  simp only [first, andCheck_iff, equal_iff, comp_apply, pair_apply, fst_apply, snd_apply,
    firstContext_apply, AuxiliaryScan.zeros_toBits, hf, hm,
    AuxiliaryBits.complement_correct, AuxiliaryBits.mask_correct,
    toBits_injective.eq_iff]
  rw [← stageLinear_toLinearMap P 0 0, AuxiliaryBits.quotient_correct]
  rfl

theorem first_correct_of_queries (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (ctx : AuxiliarySource.Context)
    {n ℓ : ℕ} (P : CL.CLFun CL.𝔽₂ (Fin n) ℓ)
    (x a b c : Fin n → CL.𝔽₂) (hq : AuxiliaryScan.QueriesCorrectAt f m ctx P 0) :
    first f m (ctx, CL.toBits x, CL.toBits a, CL.toBits b, CL.toBits c) = true ↔
      AuxiliaryQuotient.hidingPauli P x (a, b, c) := by
  obtain ⟨hf, hm⟩ := hq 0 ⟨0, by simp⟩
  exact first_correct f m ctx P x a b c hf hm

abbrev LastInput := AuxiliarySource.Context × (BitStr × BitStr × BitStr) × (BitStr × BitStr)

def leftScan (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (ℓ : ℕ) :
    PolyTimeFun LastInput AuxiliaryScan.State :=
  (AuxiliaryScan.program f m (ℓ - 1)).comp (fst.pair (fst.comp (fst.comp snd)))

def rightScan (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (ℓ : ℕ) :
    PolyTimeFun LastInput AuxiliaryScan.State :=
  (AuxiliaryScan.program f m (ℓ - 1)).comp (fst.pair (fst.comp (snd.comp snd)))

def last (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (ℓ : ℕ) :
    PolyTimeFun LastInput Bool :=
  let a := leftScan f m ℓ
  let b := rightScan f m ℓ
  andCheck (fst.comp a) (andCheck (fst.comp b)
    (andCheck (equal (fst.comp (snd.comp a)) (fst.comp (snd.comp b)))
      (equal (fst.comp (snd.comp (fst.comp snd))) (snd.comp (snd.comp snd)))))

theorem last_apply_iff (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (ℓ : ℕ)
    (ctx : AuxiliarySource.Context) (a b c v d : BitStr) :
    last f m ℓ (ctx, (a, b, c), (v, d)) = true ↔
      (AuxiliaryScan.program f m (ℓ - 1) (ctx, a)).1 = true ∧
      (AuxiliaryScan.program f m (ℓ - 1) (ctx, v)).1 = true ∧
      (AuxiliaryScan.program f m (ℓ - 1) (ctx, a)).2.1 =
        (AuxiliaryScan.program f m (ℓ - 1) (ctx, v)).2.1 ∧ b = d := by
  simp only [last, andCheck_iff, equal_iff, comp_apply, leftScan, rightScan,
    pair_apply, fst_apply, snd_apply]

theorem last_correct (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (ctx : AuxiliarySource.Context)
    {n ℓ : ℕ} {P : CL.CLFun CL.𝔽₂ (Fin n) ℓ} {T : Finset (Fin n)} (hP : P.SupportedOn T)
    (a b c v d : Fin n → CL.𝔽₂)
    (hq : ∀ j < ℓ - 1, AuxiliaryScan.QueriesCorrectAt f m ctx P j) :
    last f m ℓ (ctx, (CL.toBits a, CL.toBits b, CL.toBits c), (CL.toBits v, CL.toBits d)) = true ↔
      (∃ x, (P.truncate (ℓ - 1)).eval x = P.outputPrefix (ℓ - 1) a) ∧
      (∃ x, (P.truncate (ℓ - 1)).eval x = P.outputPrefix (ℓ - 1) v) ∧
      CLChecks.hidingRead P (a, b, c) (v, d, ()) := by
  rw [last_apply_iff]
  constructor
  · rintro ⟨ha, hv, he, hd⟩
    obtain ⟨x, hx, hxa⟩ := AuxiliaryScan.program_sound f m ctx hP a (ℓ - 1) hq ha
    obtain ⟨y, hy, hyv⟩ := AuxiliaryScan.program_sound f m ctx hP v (ℓ - 1) hq hv
    rw [hx, hy] at he
    exact ⟨⟨x, hxa⟩, ⟨y, hyv⟩, toBits_injective he, toBits_injective hd⟩
  · rintro ⟨hxa, hyv, he, hd⟩
    have ha := AuxiliaryScan.program_complete f m ctx hP a (ℓ - 1) hq hxa
    have hv := AuxiliaryScan.program_complete f m ctx hP v (ℓ - 1) hq hyv
    obtain ⟨x, hx, _⟩ := AuxiliaryScan.program_sound f m ctx hP a (ℓ - 1) hq ha
    obtain ⟨y, hy, _⟩ := AuxiliaryScan.program_sound f m ctx hP v (ℓ - 1) hq hv
    refine ⟨ha, hv, ?_, congrArg CL.toBits hd⟩
    rw [hx, hy]
    exact congrArg CL.toBits he

end MIPRE.Introspection.AuxiliaryBoundary
end

end


