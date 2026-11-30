-- Prove2me | Definitions.hex_1f.hex_90.Def_OAIQ262T175
-- name    : OAIQ262T175
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-11T18:20:13.622286+00:00
-- url     : https://prove2.me/theorems/1f90588c-5ad5-405d-b2ee-e7bd54f0afb9
-- title:
--   Definitions bundle OAIQ262T175 of the split of OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.AtomicTriangular.sharp_gaussian_minorants_with_construction`, carved from OpenAI's openai/math development (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 29 declarations of OpenAI's Lean: 29 theorems.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`Triangular_Signs_Signs00`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Signs/Signs00.lean), [`Triangular_Signs_Signs11`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Signs/Signs11.lean), [`Triangular_Taylor_TaylorWave101`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorWave101.lean), [`Triangular_Taylor_TaylorWave102`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorWave102.lean).
--
--   **Imports.** It imports the bundles `OAIQ262T066`, `OAIQ262T105`, `OAIQ262T110`, `OAIQ262T147` and `OAIQ262T148` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ262T261`.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_73.hex_f3.Def_OAIQ262T066
import Definitions.hex_6b.hex_72.Def_OAIQ262T105
import Definitions.hex_0c.hex_1c.Def_OAIQ262T110
import Definitions.hex_41.hex_ae.Def_OAIQ262T147
import Definitions.hex_d1.hex_96.Def_OAIQ262T148

section
-- module Solutions.OAIQ262_TG.Triangular_Taylor_TaylorWave101
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw1_0_1_1_calc (j : Fin 31) : taylorWaveBox 1 0 1 1 j = tw1_0_1_1 j := by
  revert j
  decide +kernel
lemma tw1_0_1_2_calc (j : Fin 31) : taylorWaveBox 1 0 1 2 j = tw1_0_1_2 j := by
  revert j
  decide +kernel
lemma tw1_0_1_3_calc (j : Fin 31) : taylorWaveBox 1 0 1 3 j = tw1_0_1_3 j := by
  revert j
  decide +kernel
lemma tw1_0_1_4_calc (j : Fin 31) : taylorWaveBox 1 0 1 4 j = tw1_0_1_4 j := by
  revert j
  decide +kernel
lemma tw1_0_1_5_calc (j : Fin 31) : taylorWaveBox 1 0 1 5 j = tw1_0_1_5 j := by
  revert j
  decide +kernel
lemma tw1_0_1_6_calc (j : Fin 31) : taylorWaveBox 1 0 1 6 j = tw1_0_1_6 j := by
  revert j
  decide +kernel
lemma tw1_0_1_7_calc (j : Fin 31) : taylorWaveBox 1 0 1 7 j = tw1_0_1_7 j := by
  revert j
  decide +kernel
lemma tw1_0_1_8_calc (j : Fin 31) : taylorWaveBox 1 0 1 8 j = tw1_0_1_8 j := by
  revert j
  decide +kernel
lemma tw1_0_1_9_calc (j : Fin 31) : taylorWaveBox 1 0 1 9 j = tw1_0_1_9 j := by
  revert j
  decide +kernel
lemma tw1_0_1_12_calc (j : Fin 31) : taylorWaveBox 1 0 1 12 j = tw1_0_1_12 j := by
  revert j
  decide +kernel
lemma tw1_0_1_13_calc (j : Fin 31) : taylorWaveBox 1 0 1 13 j = tw1_0_1_13 j := by
  revert j
  decide +kernel
lemma tw1_0_1_14_calc (j : Fin 31) : taylorWaveBox 1 0 1 14 j = tw1_0_1_14 j := by
  revert j
  decide +kernel
lemma tw1_0_1_15_calc (j : Fin 31) : taylorWaveBox 1 0 1 15 j = tw1_0_1_15 j := by
  revert j
  decide +kernel
lemma tw1_0_1_16_calc (j : Fin 31) : taylorWaveBox 1 0 1 16 j = tw1_0_1_16 j := by
  revert j
  decide +kernel
lemma tw1_0_1_17_calc (j : Fin 31) : taylorWaveBox 1 0 1 17 j = tw1_0_1_17 j := by
  revert j
  decide +kernel
lemma tw1_0_1_18_calc (j : Fin 31) : taylorWaveBox 1 0 1 18 j = tw1_0_1_18 j := by
  revert j
  decide +kernel
lemma tw1_0_1_20_calc (j : Fin 31) : taylorWaveBox 1 0 1 20 j = tw1_0_1_20 j := by
  revert j
  decide +kernel

end AtomicTriangular.FiniteCertificate
end

end OAI
end

section
-- module Solutions.OAIQ262_TG.Triangular_Taylor_TaylorWave102
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw1_0_2_0_calc (j : Fin 31) : taylorWaveBox 1 0 2 0 j = tw1_0_2_0 j := by
  revert j
  decide +kernel
lemma tw1_0_2_10_calc (j : Fin 31) : taylorWaveBox 1 0 2 10 j = tw1_0_2_10 j := by
  revert j
  decide +kernel
lemma tw1_0_2_11_calc (j : Fin 31) : taylorWaveBox 1 0 2 11 j = tw1_0_2_11 j := by
  revert j
  decide +kernel
lemma tw1_0_2_12_calc (j : Fin 31) : taylorWaveBox 1 0 2 12 j = tw1_0_2_12 j := by
  revert j
  decide +kernel
lemma tw1_0_2_13_calc (j : Fin 31) : taylorWaveBox 1 0 2 13 j = tw1_0_2_13 j := by
  revert j
  decide +kernel
lemma tw1_0_2_14_calc (j : Fin 31) : taylorWaveBox 1 0 2 14 j = tw1_0_2_14 j := by
  revert j
  decide +kernel
lemma tw1_0_2_15_calc (j : Fin 31) : taylorWaveBox 1 0 2 15 j = tw1_0_2_15 j := by
  revert j
  decide +kernel
lemma tw1_0_2_16_calc (j : Fin 31) : taylorWaveBox 1 0 2 16 j = tw1_0_2_16 j := by
  revert j
  decide +kernel
lemma tw1_0_2_17_calc (j : Fin 31) : taylorWaveBox 1 0 2 17 j = tw1_0_2_17 j := by
  revert j
  decide +kernel
lemma tw1_0_2_18_calc (j : Fin 31) : taylorWaveBox 1 0 2 18 j = tw1_0_2_18 j := by
  revert j
  decide +kernel

end AtomicTriangular.FiniteCertificate
end

end OAI
end

section
-- module Solutions.OAIQ262_TG.Triangular_Signs_Signs00
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval
lemma bs0_0_0_12_calc (r : Fin 8) : bernsteinRowsBox 20 (ordinarySignRowBox 0 0 tr0_0_0) 12 r = bs0_0_0_12 r := by
  revert r
  decide +kernel
end AtomicTriangular.FiniteCertificate
end

end OAI
end

section
-- module Solutions.OAIQ262_TG.Triangular_Signs_Signs11
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval
lemma bs1_1_0_11_calc (r : Fin 8) : bernsteinRowsBox 20 (ordinarySignRowBox 1 1 tr1_1_0) 11 r = bs1_1_0_11 r := by
  revert r
  decide +kernel
end AtomicTriangular.FiniteCertificate
end

end OAI
end


