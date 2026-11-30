-- Prove2me | Definitions.hex_c5.hex_4d.Def_OAIQ262T183
-- name    : OAIQ262T183
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-11T18:26:56.397663+00:00
-- url     : https://prove2.me/theorems/c54dc773-69cc-41cc-86ad-f9f90edd7379
-- title:
--   Definitions bundle OAIQ262T183 of the split of OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.AtomicTriangular.sharp_gaussian_minorants_with_construction`, carved from OpenAI's openai/math development (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 28 declarations of OpenAI's Lean: 28 theorems.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`Triangular_Signs_Signs00`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Signs/Signs00.lean), [`Triangular_Signs_Signs11`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Signs/Signs11.lean), [`Triangular_Taylor_TaylorWave114`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorWave114.lean), [`Triangular_Taylor_TaylorWave115`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorWave115.lean).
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
-- module Solutions.OAIQ262_TG.Triangular_Taylor_TaylorWave114
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw1_1_4_1_calc (j : Fin 31) : taylorWaveBox 1 1 4 1 j = tw1_1_4_1 j := by
  revert j
  decide +kernel
lemma tw1_1_4_2_calc (j : Fin 31) : taylorWaveBox 1 1 4 2 j = tw1_1_4_2 j := by
  revert j
  decide +kernel
lemma tw1_1_4_3_calc (j : Fin 31) : taylorWaveBox 1 1 4 3 j = tw1_1_4_3 j := by
  revert j
  decide +kernel
lemma tw1_1_4_4_calc (j : Fin 31) : taylorWaveBox 1 1 4 4 j = tw1_1_4_4 j := by
  revert j
  decide +kernel
lemma tw1_1_4_5_calc (j : Fin 31) : taylorWaveBox 1 1 4 5 j = tw1_1_4_5 j := by
  revert j
  decide +kernel
lemma tw1_1_4_6_calc (j : Fin 31) : taylorWaveBox 1 1 4 6 j = tw1_1_4_6 j := by
  revert j
  decide +kernel
lemma tw1_1_4_7_calc (j : Fin 31) : taylorWaveBox 1 1 4 7 j = tw1_1_4_7 j := by
  revert j
  decide +kernel
lemma tw1_1_4_8_calc (j : Fin 31) : taylorWaveBox 1 1 4 8 j = tw1_1_4_8 j := by
  revert j
  decide +kernel
lemma tw1_1_4_9_calc (j : Fin 31) : taylorWaveBox 1 1 4 9 j = tw1_1_4_9 j := by
  revert j
  decide +kernel
lemma tw1_1_4_17_calc (j : Fin 31) : taylorWaveBox 1 1 4 17 j = tw1_1_4_17 j := by
  revert j
  decide +kernel
lemma tw1_1_4_18_calc (j : Fin 31) : taylorWaveBox 1 1 4 18 j = tw1_1_4_18 j := by
  revert j
  decide +kernel
lemma tw1_1_4_19_calc (j : Fin 31) : taylorWaveBox 1 1 4 19 j = tw1_1_4_19 j := by
  revert j
  decide +kernel
lemma tw1_1_4_20_calc (j : Fin 31) : taylorWaveBox 1 1 4 20 j = tw1_1_4_20 j := by
  revert j
  decide +kernel

end AtomicTriangular.FiniteCertificate
end

end OAI
end

section
-- module Solutions.OAIQ262_TG.Triangular_Taylor_TaylorWave115
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw1_1_5_0_calc (j : Fin 31) : taylorWaveBox 1 1 5 0 j = tw1_1_5_0 j := by
  revert j
  decide +kernel
lemma tw1_1_5_1_calc (j : Fin 31) : taylorWaveBox 1 1 5 1 j = tw1_1_5_1 j := by
  revert j
  decide +kernel
lemma tw1_1_5_10_calc (j : Fin 31) : taylorWaveBox 1 1 5 10 j = tw1_1_5_10 j := by
  revert j
  decide +kernel
lemma tw1_1_5_11_calc (j : Fin 31) : taylorWaveBox 1 1 5 11 j = tw1_1_5_11 j := by
  revert j
  decide +kernel
lemma tw1_1_5_12_calc (j : Fin 31) : taylorWaveBox 1 1 5 12 j = tw1_1_5_12 j := by
  revert j
  decide +kernel
lemma tw1_1_5_13_calc (j : Fin 31) : taylorWaveBox 1 1 5 13 j = tw1_1_5_13 j := by
  revert j
  decide +kernel
lemma tw1_1_5_14_calc (j : Fin 31) : taylorWaveBox 1 1 5 14 j = tw1_1_5_14 j := by
  revert j
  decide +kernel
lemma tw1_1_5_15_calc (j : Fin 31) : taylorWaveBox 1 1 5 15 j = tw1_1_5_15 j := by
  revert j
  decide +kernel
lemma tw1_1_5_16_calc (j : Fin 31) : taylorWaveBox 1 1 5 16 j = tw1_1_5_16 j := by
  revert j
  decide +kernel
lemma tw1_1_5_17_calc (j : Fin 31) : taylorWaveBox 1 1 5 17 j = tw1_1_5_17 j := by
  revert j
  decide +kernel
lemma tw1_1_5_18_calc (j : Fin 31) : taylorWaveBox 1 1 5 18 j = tw1_1_5_18 j := by
  revert j
  decide +kernel
lemma tw1_1_5_19_calc (j : Fin 31) : taylorWaveBox 1 1 5 19 j = tw1_1_5_19 j := by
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
lemma bs0_0_0_15_calc (r : Fin 8) : bernsteinRowsBox 20 (ordinarySignRowBox 0 0 tr0_0_0) 15 r = bs0_0_0_15 r := by
  revert r
  decide +kernel
lemma bs0_0_0_16_calc (r : Fin 8) : bernsteinRowsBox 20 (ordinarySignRowBox 0 0 tr0_0_0) 16 r = bs0_0_0_16 r := by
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
lemma bs1_1_0_10_calc (r : Fin 8) : bernsteinRowsBox 20 (ordinarySignRowBox 1 1 tr1_1_0) 10 r = bs1_1_0_10 r := by
  revert r
  decide +kernel
end AtomicTriangular.FiniteCertificate
end

end OAI
end


