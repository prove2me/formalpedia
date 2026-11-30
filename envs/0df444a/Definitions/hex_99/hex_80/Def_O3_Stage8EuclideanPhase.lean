-- Prove2me | Definitions.hex_99.hex_80.Def_O3_Stage8EuclideanPhase
-- name    : O3_Stage8EuclideanPhase
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:13:19.670855+00:00
-- url     : https://prove2.me/theorems/99809693-8692-5646-8f30-02228601b84d
-- title:
--   Stage8 Euclidean Phase
-- statement:
--   Definitions and structural lemmas for Stage8 Euclidean Phase, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanPhase.lean

import Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights
import Definitions.hex_85.hex_a1.Def_O3_Stage8EuclideanMinimizer
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
set_option autoImplicit true
namespace O3
noncomputable def euclideanBarycenter {d : ℕ} (A a : ℝ)
    (x z : Vec d) : Vec d :=
  (A + a)⁻¹ • (A • x + a • z)
structure EuclideanEstimateState (d : ℕ) where
  accelerated : Vec d
  cumulativeGradient : Vec d
mutual
  noncomputable def euclideanEstimateState {d : ℕ}
      (P : AdmissibleInstance d 2) (M : ℝ) : ℕ → EuclideanEstimateState d
    | 0 => ⟨P.x0, 0⟩
    | k + 1 =>
        let A := euclideanA k
        let a := euclideanWeight A
        let state := euclideanEstimateState P M k
        let z := Stage8EuclideanMinimizer.euclideanPsiMinimizer M P.x0
          state.cumulativeGradient
        let y := euclideanBarycenter A a state.accelerated z
        let observation := P.oracle.observe y
        let sNext := state.cumulativeGradient + a • observation.gradient
        let zNext := Stage8EuclideanMinimizer.euclideanPsiMinimizer M P.x0 sNext
        ⟨euclideanBarycenter A a state.accelerated zNext, sNext⟩
end
noncomputable def euclideanEstimateMinimizer {d : ℕ}
    (P : AdmissibleInstance d 2) (M : ℝ) (k : ℕ) : Vec d :=
  Stage8EuclideanMinimizer.euclideanPsiMinimizer M P.x0
    (euclideanEstimateState P M k).cumulativeGradient
noncomputable def euclideanEstimateQuery {d : ℕ}
    (P : AdmissibleInstance d 2) (M : ℝ) (k : ℕ) : Vec d :=
  euclideanBarycenter (euclideanA k) (euclideanWeight (euclideanA k))
    (euclideanEstimateState P M k).accelerated
    (euclideanEstimateMinimizer P M k)
noncomputable def euclideanEstimateObservation {d : ℕ}
    (P : AdmissibleInstance d 2) (M : ℝ) (k : ℕ) : Observation d :=
  P.oracle.observe (euclideanEstimateQuery P M k)
noncomputable def euclideanEstimateConstant {d : ℕ}
    (P : AdmissibleInstance d 2) (M : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      let a := euclideanWeight (euclideanA k)
      let observation := euclideanEstimateObservation P M k
      euclideanEstimateConstant P M k +
        a * (observation.value +
          pairing observation.gradient (P.x0 - observation.point))
noncomputable def euclideanEstimateFunction {d : ℕ}
    (P : AdmissibleInstance d 2) (M : ℝ) : ℕ → Vec d → ℝ
  | 0 => fun x => M / 2 * (lpNorm 2 (x - P.x0)) ^ (2 : ℕ)
  | k + 1 => fun x =>
      let a := euclideanWeight (euclideanA k)
      let observation := euclideanEstimateObservation P M k
      euclideanEstimateFunction P M k x +
        a * (observation.value +
          pairing observation.gradient (x - observation.point))
noncomputable def euclideanEstimateMinimum {d : ℕ}
    (P : AdmissibleInstance d 2) (M : ℝ) (k : ℕ) : ℝ :=
  euclideanEstimateFunction P M k (euclideanEstimateMinimizer P M k)
noncomputable def euclideanEstimateGuard {d : ℕ}
    (P : AdmissibleInstance d 2) (M : ℝ) (k : ℕ) : GuardCheck :=
  let atY := euclideanEstimateObservation P M k
  let xNext := (euclideanEstimateState P M (k + 1)).accelerated
  let atX := P.oracle.observe xNext
  upperModelGuard atY.value atX.value
    (pairing atY.gradient (xNext - atY.point))
    ((lpNorm 2 (xNext - atY.point)) ^ (2 : ℕ)) M
def EuclideanEstimateAccepted {d : ℕ}
    (P : AdmissibleInstance d 2) (M : ℝ) (m : ℕ) : Prop :=
  ∀ k, k < m → (euclideanEstimateGuard P M k).Holds
end O3


