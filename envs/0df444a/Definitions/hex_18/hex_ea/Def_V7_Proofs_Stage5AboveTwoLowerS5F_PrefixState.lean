-- Prove2me | Definitions.hex_18.hex_ea.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixState
-- name    : V7_Proofs_Stage5AboveTwoLowerS5F_PrefixState
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T17:15:35.489297+00:00
-- url     : https://prove2.me/theorems/18ea2413-8c56-450f-99bc-c67bd94d1d78
-- title:
--   Prefix State
-- statement:
--   Definitions and structural lemmas for Prefix State, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PrefixState.lean

import Definitions.hex_d8.hex_70.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_PhysicalLower
import Theorems.hex_90.hex_f5.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_exists_unused_max_coordinate

set_option autoImplicit true
namespace V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLowerS5A2Envelope
structure PrefixParameters (p : ℝ) (d T : ℕ) where
  algorithm : DeterministicExactPairAlgorithm d
  kernel : SmoothingKernelData p d
  delta : ℝ
  chi : ℝ
  beta : ℝ
  T_pos : 0 < T
  T_le_d : T ≤ d
def firstCoordinate (P : PrefixParameters p d T) : Fin d :=
  ⟨0, lt_of_lt_of_le P.T_pos P.T_le_d⟩
structure ResistingPrefixState (d : ℕ) where
  sigmaPrefix : List (Fin d)
  xiPrefix : List ℝ
  obsPrefix : List (Observation d)
def initialState (d : ℕ) : ResistingPrefixState d := ⟨[], [], []⟩
def priorSigma (P : PrefixParameters p d T) (state : ResistingPrefixState d)
    (s : ℕ) : Fin d :=
  state.sigmaPrefix.getD s (firstCoordinate P)
noncomputable def stepQuery (P : PrefixParameters p d T) (t : ℕ)
    (state : ResistingPrefixState d) : Point d :=
  if t = 0 then 0 else P.algorithm.nextQuery 0 state.obsPrefix
noncomputable def stepSigma (P : PrefixParameters p d T) (t : ℕ)
    (state : ResistingPrefixState d) : Fin d :=
  if ht : t < T then
    Classical.choose
      (exists_unused_max_coordinate P.T_le_d ht (priorSigma P state)
        (stepQuery P t state))
  else firstCoordinate P
noncomputable def stepXi (P : PrefixParameters p d T) (t : ℕ)
    (state : ResistingPrefixState d) : ℝ :=
  resistingSign ((stepQuery P t state) (stepSigma P t state))
noncomputable def piece (P : PrefixParameters p d T) (state : ResistingPrefixState d)
    (t i : ℕ) (x : Point d) : ℝ :=
  let sigmas := state.sigmaPrefix ++ [stepSigma P t state]
  let xis := state.xiPrefix ++ [stepXi P t state]
  xis.getD i 0 * x (sigmas.getD i (firstCoordinate P)) - (i : ℝ) * P.delta
noncomputable def stepG (P : PrefixParameters p d T) (t : ℕ)
    (state : ResistingPrefixState d) (x : Point d) : ℝ :=
  let values := (Finset.range (t + 1)).image (fun i => piece P state t i x)
  values.max' (by
    refine ⟨piece P state t 0 x, Finset.mem_image.mpr ?_⟩
    exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ t), rfl⟩)
noncomputable def stepH (P : PrefixParameters p d T) (t : ℕ)
    (state : ResistingPrefixState d) (x : Point d) : ℝ :=
  max (stepG P t state x / 2) (lpNorm p x - 3 / 2)
noncomputable def stepOracle (P : PrefixParameters p d T) (t : ℕ)
    (state : ResistingPrefixState d) : PairOracle d :=
  { value := fun x => P.beta * (P.kernel.smooth P.chi (stepH P t state)).value x
    gradient := fun x => P.beta • (P.kernel.smooth P.chi (stepH P t state)).gradient x }
noncomputable def advance (P : PrefixParameters p d T) (t : ℕ)
    (state : ResistingPrefixState d) : ResistingPrefixState d :=
  { sigmaPrefix := state.sigmaPrefix ++ [stepSigma P t state]
    xiPrefix := state.xiPrefix ++ [stepXi P t state]
    obsPrefix := state.obsPrefix ++
      [(stepOracle P t state).observe (stepQuery P t state)] }
noncomputable def prefixState (P : PrefixParameters p d T) :
    ℕ → ResistingPrefixState d
  | 0 => initialState d
  | t + 1 => advance P t (prefixState P t)
noncomputable def query (P : PrefixParameters p d T) (t : ℕ) : Point d :=
  stepQuery P t (prefixState P t)
noncomputable def sigma (P : PrefixParameters p d T) (t : ℕ) : Fin d :=
  stepSigma P t (prefixState P t)
noncomputable def xi (P : PrefixParameters p d T) (t : ℕ) : ℝ :=
  stepXi P t (prefixState P t)
noncomputable def partialG (P : PrefixParameters p d T) (t : ℕ) : Point d → ℝ :=
  stepG P t (prefixState P t)
noncomputable def partialH (P : PrefixParameters p d T) (t : ℕ) : Point d → ℝ :=
  stepH P t (prefixState P t)
noncomputable def partialOracle (P : PrefixParameters p d T) (t : ℕ) : PairOracle d :=
  stepOracle P t (prefixState P t)
end V7.Stage5AboveTwoLowerS5F


