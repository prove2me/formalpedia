-- Prove2me | Definitions.hex_63.hex_f7.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Machine
-- name    : V7_Proofs_Stage4AboveTwoFinalTrial_Machine
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:22:23.700276+00:00
-- url     : https://prove2.me/theorems/63f7a5f4-07eb-5855-80d4-a7554c322156
-- title:
--   Machine
-- statement:
--   Definitions and structural lemmas for Machine, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Machine.lean

import Definitions.hex_6b.hex_b2.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Trajectory
set_option autoImplicit true
namespace V7.Stage4AboveTwoFinalTrial
open V7.Stage3BelowTwoS3F
noncomputable local instance machinePropDecidable (q : Prop) : Decidable q :=
  Classical.propDecidable q
noncomputable def dualProgram (p eps M D eta : ℝ) (n k : ℕ)
    (center : Point d) (q r : Point d) (G : VectorSeq d)
    (previous : Observation d) (guards : List (ObservableGuardCheck d)) :
    (fuel : ℕ) → Program d fuel
  | 0 => .finish guards (.radius previous)
  | fuel + 1 =>
      let qNext := q - increment p eta n (n - 1 - k) • aboveMirrorMap p r
      .query (center + D • qNext) fun obs =>
        if lpNorm (conjugateExponent p) obs.gradient ≤ eps then
          .finish guards (.success obs)
        else
          let check := cocoCheck previous obs
          let guardsNext := guards ++ [check]
          if cocoPairHolds p M previous obs then
            let GNext : VectorSeq d := fun i =>
              if i = k + 1 then normalizedGradient M D obs else G i
            let rNext := r - weightedSum (k + 2)
              (fun i => coeffB p eta n (n - i) (n - 1 - k)) GNext
            dualProgram p eps M D eta n (k + 1) center qNext rNext GNext obs
              guardsNext fuel
          else .finish guardsNext (.scale check)
def phaseOneBudget (nD : ℕ) : ℕ → ℕ
  | 0 => nD
  | fuel + 1 => phaseOneBudget nD fuel + 1
noncomputable def phaseOneProgram (p eps M D eta₁ eta₂ : ℝ)
    (x0 : Point d) (n₁ n₂ k : ℕ) (state : PrimalState d)
    (previous : Observation d) (guards : List (ObservableGuardCheck d)) :
    (fuel : ℕ) → Program d (phaseOneBudget n₂ fuel)
  | 0 =>
      let center := previous.point
      let G0 := normalizedGradient M D previous
      let G : VectorSeq d := fun i => if i = 0 then G0 else 0
      let r0 := -(coeffB p eta₂ n₂ n₂ n₂) • G0
      dualProgram p eps M D eta₂ n₂ 0 center 0 r0 G previous guards n₂
  | fuel + 1 =>
      let sNext := state.s - increment p eta₁ n₁ k • normalizedGradient M D previous
      let vNext := aboveMirrorMap p sNext
      let xNext :=
        (weight p eta₁ n₁ k / weight p eta₁ n₁ (k + 1)) • state.x +
        (increment p eta₁ n₁ (k + 1) / weight p eta₁ n₁ (k + 1)) • vNext +
        (increment p eta₁ n₁ k / weight p eta₁ n₁ (k + 1)) •
          (vNext - state.v)
      .query (x0 + D • xNext) fun obs =>
        if lpNorm (conjugateExponent p) obs.gradient ≤ eps then
          .finish guards (.success obs)
        else
          let check := cocoCheck previous obs
          let guardsNext := guards ++ [check]
          if cocoPairHolds p M previous obs then
            phaseOneProgram p eps M D eta₁ eta₂ x0 n₁ n₂ (k + 1)
              ⟨sNext, vNext, xNext⟩ obs guardsNext fuel
          else .finish guardsNext (.scale check)
noncomputable def aboveLocalTrial (p eps : ℝ) (x0 : Point d)
    (nf nd : ℕ) : LocalTrial d :=
  programTrial fun M D cached =>
    ⟨phaseOneBudget nd nf,
      phaseOneProgram p eps M D (etaF p) (etaD p eps M D) x0 nf nd 0
        ⟨0, 0, 0⟩ cached.observation [] nf⟩
end V7.Stage4AboveTwoFinalTrial


