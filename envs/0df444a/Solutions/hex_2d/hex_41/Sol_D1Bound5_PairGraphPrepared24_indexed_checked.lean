-- Prove2me | solution 1 for D1Bound5.PairGraphPrepared24.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:54:28.206913+00:00
-- url     : https://prove2.me/submissions/c4c3402d-1a19-4275-a65c-5bc5732bbafe

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_94.hex_eb.Def_D1Bound5_PairClosureWitness_Definitions
import Definitions.hex_31.hex_8f.Def_D1Bound5_SmallPairGraphInputs24_Definitions_001
import Definitions.hex_18.hex_a2.Def_D1Bound5_SmallPairGraphInputs24_Definitions_002
import Definitions.hex_ef.hex_2f.Def_D1Bound5_SmallPairGraphWitnessData24_Definitions_001
import Definitions.hex_3b.hex_06.Def_D1Bound5_SmallPairGraphWitnessData24_Definitions_003
import Theorems.hex_18.hex_ab.Thm_D1Bound5_PairGraphPrepared24_indexed_chunk00_checked
import Theorems.hex_0c.hex_9d.Thm_D1Bound5_PairGraphPrepared24_indexed_chunk01_checked
import Theorems.hex_ce.hex_c3.Thm_D1Bound5_PairGraphPrepared24_indexed_chunk02_checked
import Theorems.hex_7c.hex_cf.Thm_D1Bound5_PairGraphPrepared24_indexed_chunk03_checked
import Theorems.hex_9b.hex_9d.Thm_D1Bound5_PairGraphPrepared24_indexed_chunk04_checked
import Theorems.hex_47.hex_28.Thm_D1Bound5_PairGraphPrepared24_indexed_chunk05_checked
import Theorems.hex_50.hex_57.Thm_D1Bound5_PairGraphPrepared24_indexed_chunk06_checked
import Theorems.hex_ec.hex_f1.Thm_D1Bound5_PairGraphPrepared24_indexed_chunk07_checked
import Theorems.hex_86.hex_fe.Thm_D1Bound5_PairGraphPrepared24_indexed_chunk08_checked
import Theorems.hex_14.hex_f3.Thm_D1Bound5_PairGraphPrepared24_indexed_chunk09_checked
import Theorems.hex_ac.hex_49.Thm_D1Bound5_PairGraphPrepared24_indexed_chunk10_checked
import Theorems.hex_cf.hex_a4.Thm_D1Bound5_PairGraphPrepared24_indexed_chunk11_checked
import Theorems.hex_2e.hex_a8.Thm_D1Bound5_PairGraphPrepared24_indexed_chunk12_checked
import Theorems.hex_93.hex_be.Thm_D1Bound5_PairGraphPrepared24_indexed_chunk13_checked
import Theorems.hex_6f.hex_e2.Thm_D1Bound5_PairGraphPrepared24_indexed_coverage_checked
import Theorems.hex_30.hex_35.Thm_D1Bound5_pairClosureIndexedWitnessBool_of_checked_parts
import Theorems.hex_db.hex_0e.Thm_D1Bound5_pairIndexedWitnessesCheckedBool_of_prefix_drop

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared24

theorem _root_.solution :
    pairClosureIndexedWitnessBool smallPairA_24 smallPairB_24 anchorRoot
      (10^1100) smallPairClosure_24 witnesses destinations = true := by
  apply pairClosureIndexedWitnessBool_of_checked_parts
    smallPairA_24 smallPairB_24 anchorRoot (10^1100) smallPairClosure_24
    witnesses destinations indexed_coverage_checked
  have h894 : pairIndexedWitnessesCheckedBool smallPairA_24 smallPairB_24 anchorRoot
      (10^1100) smallPairClosure_24 (witnesses.drop 894) (destinations.drop 894) = true := by
    rfl
  have h832 : pairIndexedWitnessesCheckedBool smallPairA_24 smallPairB_24 anchorRoot
      (10^1100) smallPairClosure_24 (witnesses.drop 832) (destinations.drop 832) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_24 smallPairB_24 anchorRoot (10^1100) smallPairClosure_24 62
      (witnesses.drop 832) (destinations.drop 832) indexed_chunk13_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h894
  have h768 : pairIndexedWitnessesCheckedBool smallPairA_24 smallPairB_24 anchorRoot
      (10^1100) smallPairClosure_24 (witnesses.drop 768) (destinations.drop 768) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_24 smallPairB_24 anchorRoot (10^1100) smallPairClosure_24 64
      (witnesses.drop 768) (destinations.drop 768) indexed_chunk12_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h832
  have h704 : pairIndexedWitnessesCheckedBool smallPairA_24 smallPairB_24 anchorRoot
      (10^1100) smallPairClosure_24 (witnesses.drop 704) (destinations.drop 704) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_24 smallPairB_24 anchorRoot (10^1100) smallPairClosure_24 64
      (witnesses.drop 704) (destinations.drop 704) indexed_chunk11_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h768
  have h640 : pairIndexedWitnessesCheckedBool smallPairA_24 smallPairB_24 anchorRoot
      (10^1100) smallPairClosure_24 (witnesses.drop 640) (destinations.drop 640) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_24 smallPairB_24 anchorRoot (10^1100) smallPairClosure_24 64
      (witnesses.drop 640) (destinations.drop 640) indexed_chunk10_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h704
  have h576 : pairIndexedWitnessesCheckedBool smallPairA_24 smallPairB_24 anchorRoot
      (10^1100) smallPairClosure_24 (witnesses.drop 576) (destinations.drop 576) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_24 smallPairB_24 anchorRoot (10^1100) smallPairClosure_24 64
      (witnesses.drop 576) (destinations.drop 576) indexed_chunk09_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h640
  have h512 : pairIndexedWitnessesCheckedBool smallPairA_24 smallPairB_24 anchorRoot
      (10^1100) smallPairClosure_24 (witnesses.drop 512) (destinations.drop 512) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_24 smallPairB_24 anchorRoot (10^1100) smallPairClosure_24 64
      (witnesses.drop 512) (destinations.drop 512) indexed_chunk08_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h576
  have h448 : pairIndexedWitnessesCheckedBool smallPairA_24 smallPairB_24 anchorRoot
      (10^1100) smallPairClosure_24 (witnesses.drop 448) (destinations.drop 448) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_24 smallPairB_24 anchorRoot (10^1100) smallPairClosure_24 64
      (witnesses.drop 448) (destinations.drop 448) indexed_chunk07_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h512
  have h384 : pairIndexedWitnessesCheckedBool smallPairA_24 smallPairB_24 anchorRoot
      (10^1100) smallPairClosure_24 (witnesses.drop 384) (destinations.drop 384) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_24 smallPairB_24 anchorRoot (10^1100) smallPairClosure_24 64
      (witnesses.drop 384) (destinations.drop 384) indexed_chunk06_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h448
  have h320 : pairIndexedWitnessesCheckedBool smallPairA_24 smallPairB_24 anchorRoot
      (10^1100) smallPairClosure_24 (witnesses.drop 320) (destinations.drop 320) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_24 smallPairB_24 anchorRoot (10^1100) smallPairClosure_24 64
      (witnesses.drop 320) (destinations.drop 320) indexed_chunk05_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h384
  have h256 : pairIndexedWitnessesCheckedBool smallPairA_24 smallPairB_24 anchorRoot
      (10^1100) smallPairClosure_24 (witnesses.drop 256) (destinations.drop 256) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_24 smallPairB_24 anchorRoot (10^1100) smallPairClosure_24 64
      (witnesses.drop 256) (destinations.drop 256) indexed_chunk04_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h320
  have h192 : pairIndexedWitnessesCheckedBool smallPairA_24 smallPairB_24 anchorRoot
      (10^1100) smallPairClosure_24 (witnesses.drop 192) (destinations.drop 192) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_24 smallPairB_24 anchorRoot (10^1100) smallPairClosure_24 64
      (witnesses.drop 192) (destinations.drop 192) indexed_chunk03_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h256
  have h128 : pairIndexedWitnessesCheckedBool smallPairA_24 smallPairB_24 anchorRoot
      (10^1100) smallPairClosure_24 (witnesses.drop 128) (destinations.drop 128) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_24 smallPairB_24 anchorRoot (10^1100) smallPairClosure_24 64
      (witnesses.drop 128) (destinations.drop 128) indexed_chunk02_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h192
  have h064 : pairIndexedWitnessesCheckedBool smallPairA_24 smallPairB_24 anchorRoot
      (10^1100) smallPairClosure_24 (witnesses.drop 64) (destinations.drop 64) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_24 smallPairB_24 anchorRoot (10^1100) smallPairClosure_24 64
      (witnesses.drop 64) (destinations.drop 64) indexed_chunk01_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h128
  have h000 : pairIndexedWitnessesCheckedBool smallPairA_24 smallPairB_24 anchorRoot
      (10^1100) smallPairClosure_24 (witnesses.drop 0) (destinations.drop 0) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_24 smallPairB_24 anchorRoot (10^1100) smallPairClosure_24 64
      (witnesses.drop 0) (destinations.drop 0) indexed_chunk00_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h064
  simpa only [List.drop_zero] using h000



end D1Bound5
end
