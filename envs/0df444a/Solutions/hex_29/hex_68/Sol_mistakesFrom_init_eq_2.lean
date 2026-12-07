-- Prove2me | solution 2 for mistakesFrom_init_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:13:56.465478+00:00
-- url     : https://prove2.me/submissions/6c0e8c73-01d3-42d9-9b99-adb4f3c144ac

module
public import Definitions.hex_61.hex_1d.Def_LeanPool_FormalLearningTheory_Criterion_Online
public import Mathlib.Order.Lattice.Nat
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d1.hex_ff.Def_LeanPool_FormalLearningTheory_Complexity_GameInfra
set_option autoImplicit true
@[expose] public section
public section
theorem solution {X : Type}
    (L : OnlineLearner X Bool) (c : X → Bool) (seq : List X) :
    L.mistakesFrom L.init c seq = L.mistakes c seq := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
