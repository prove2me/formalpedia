-- Prove2me | Definitions.hex_37.hex_8a.Def_V7_Proofs_Stage1E03_SourceData
-- name    : V7_Proofs_Stage1E03_SourceData
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:06:20.449786+00:00
-- url     : https://prove2.me/theorems/378aa040-2601-5e63-adad-377930bb6615
-- title:
--   Source Data
-- statement:
--   Definitions and structural lemmas for Source Data, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/SourceData.lean

import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
set_option autoImplicit true
open scoped BigOperators
namespace V7
namespace Stage1E03
noncomputable def sourceEstimateState (oracle : PairOracle d) (M : ℝ)
    (x0 : Point d) : ℕ → O3.EuclideanEstimateState d
  | 0 => ⟨x0, 0⟩
  | k + 1 =>
      nextEstimateState M x0 k (sourceEstimateState oracle M x0 k)
        (oracle.observe (estimateQuery M x0 k (sourceEstimateState oracle M x0 k)))
noncomputable def sourceEstimateMinimizer (oracle : PairOracle d) (M : ℝ)
    (x0 : Point d) (k : ℕ) : Point d :=
  O3.Stage8EuclideanMinimizer.euclideanPsiMinimizer M x0
    (sourceEstimateState oracle M x0 k).cumulativeGradient
noncomputable def sourcePhaseAWeight : ℕ → ℝ
  | 0 => 0
  | k + 1 => O3.euclideanWeight (O3.euclideanA k)
noncomputable def sourcePhaseAData (inst : PositiveInstance 2 d x0)
    (M D : ℝ) (m : ℕ) : EuclideanGapData d m where
  x0 := x0
  inst := inst
  M := M
  D := D
  A := O3.euclideanA
  a := sourcePhaseAWeight
  x := fun k => (sourceEstimateState inst.oracle M x0 k).accelerated
  w := fun k => sourceEstimateMinimizer inst.oracle M x0 k
  y := fun k => estimateQuery M x0 k (sourceEstimateState inst.oracle M x0 k)
  trace := (List.range m).flatMap fun k =>
    [inst.oracle.observe (estimateQuery M x0 k
      (sourceEstimateState inst.oracle M x0 k)),
     inst.oracle.observe (sourceEstimateState inst.oracle M x0 (k + 1)).accelerated]
noncomputable def sourcePhaseBData (inst : PositiveInstance 2 d x0)
    (M : ℝ) (n : ℕ) (U : Point d) : OGMGData d n :=
  let cfg := O3.stage9ExecutionConfig n inst.oracle M U
  { oracle := inst.oracle
    M := M
    fstar := inst.fstar
    U := U
    theta := O3.stage9Theta n
    u := fun i => (O3.ogmgState cfg i).current
    v := O3.ogmgV cfg
    vMinusOne := U
    trace := ((List.range (n + 1)).map fun i =>
      inst.oracle.observe (O3.ogmgState cfg i).current) ++
      [inst.oracle.observe (O3.ogmgV cfg n)] }
end Stage1E03
end V7


