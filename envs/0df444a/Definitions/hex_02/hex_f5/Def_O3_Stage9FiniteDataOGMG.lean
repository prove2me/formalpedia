-- Prove2me | Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
-- name    : O3_Stage9FiniteDataOGMG
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:13:48.724959+00:00
-- url     : https://prove2.me/theorems/02f52c3c-d92d-4ed2-94a9-1280ab3c2d22
-- title:
--   Stage9 Finite Data OGMG
-- statement:
--   Definitions and structural lemmas for Stage9 Finite Data OGMG, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9FiniteDataOGMG.lean

import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
set_option autoImplicit true
open scoped BigOperators
namespace O3
noncomputable def stage9ActualPsi (cfg : OGMGExecutionConfig d)
    (fstar : ℝ) (i : ℕ) : ℝ :=
  Stage9Certificate.ogmgPsi cfg.M fstar
    (ogmgFunctionValue cfg) (ogmgGradientSq cfg) i
noncomputable def stage9ActualI (cfg : OGMGExecutionConfig d)
    (fstar : ℝ) (i j : ℕ) : ℝ :=
  Stage9Certificate.ogmgI (stage9ActualPsi cfg fstar)
    (ogmgPairTerm cfg) i j
def FiniteDataOGMGStatement : Prop :=
  ∀ (d : ℕ) (oracle : PairOracle d) (U : Vec d) (M fstar : ℝ) (n : ℕ),
    0 < M → 1 ≤ n →
    let cfg := stage9ExecutionConfig n oracle M U
    OGMGAllInterpolationGuardsHold cfg →
    (ogmgTerminalDescentCheck cfg).Holds →
    fstar ≤ (ogmgTerminalObservation cfg).value →
    (lpNorm 2 (ogmgGradient cfg n)) ^ (2 : ℕ) ≤
        2 * M * (ogmgFunctionValue cfg 0 - fstar) /
          (stage9Theta n 0) ^ (2 : ℕ) ∧
      (n + 1 : ℝ) / Real.sqrt 2 ≤ stage9Theta n 0
end O3


