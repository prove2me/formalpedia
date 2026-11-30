-- Prove2me | Definitions.hex_b0.hex_ab.Def_OAIQ262T169
-- name    : OAIQ262T169
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-11T18:12:02.803667+00:00
-- url     : https://prove2.me/theorems/b0ab4ed5-d84e-4722-ad86-5bb141819058
-- title:
--   Definitions bundle OAIQ262T169 of the split of OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.AtomicTriangular.sharp_gaussian_minorants_with_construction`, carved from OpenAI's openai/math development (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 26 declarations of OpenAI's Lean: 26 theorems.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`Triangular_Taylor_TaylorWave010`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorWave010.lean), [`Triangular_Taylor_TaylorWave011`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorWave011.lean), [`Triangular_Taylor_TaylorWave012`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorWave012.lean), [`Triangular_Taylor_TaylorWave013`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorWave013.lean).
--
--   **Imports.** It imports the bundle `OAIQ262T148` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ262T261`.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_d1.hex_96.Def_OAIQ262T148

section
-- module Solutions.OAIQ262_TG.Triangular_Taylor_TaylorWave010
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw0_1_0_9_calc (j : Fin 31) : taylorWaveBox 0 1 0 9 j = tw0_1_0_9 j := by
  revert j
  decide +kernel

end AtomicTriangular.FiniteCertificate
end

end OAI
end

section
-- module Solutions.OAIQ262_TG.Triangular_Taylor_TaylorWave011
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw0_1_1_0_calc (j : Fin 31) : taylorWaveBox 0 1 1 0 j = tw0_1_1_0 j := by
  revert j
  decide +kernel
lemma tw0_1_1_1_calc (j : Fin 31) : taylorWaveBox 0 1 1 1 j = tw0_1_1_1 j := by
  revert j
  decide +kernel
lemma tw0_1_1_2_calc (j : Fin 31) : taylorWaveBox 0 1 1 2 j = tw0_1_1_2 j := by
  revert j
  decide +kernel
lemma tw0_1_1_3_calc (j : Fin 31) : taylorWaveBox 0 1 1 3 j = tw0_1_1_3 j := by
  revert j
  decide +kernel
lemma tw0_1_1_4_calc (j : Fin 31) : taylorWaveBox 0 1 1 4 j = tw0_1_1_4 j := by
  revert j
  decide +kernel
lemma tw0_1_1_5_calc (j : Fin 31) : taylorWaveBox 0 1 1 5 j = tw0_1_1_5 j := by
  revert j
  decide +kernel
lemma tw0_1_1_6_calc (j : Fin 31) : taylorWaveBox 0 1 1 6 j = tw0_1_1_6 j := by
  revert j
  decide +kernel
lemma tw0_1_1_7_calc (j : Fin 31) : taylorWaveBox 0 1 1 7 j = tw0_1_1_7 j := by
  revert j
  decide +kernel
lemma tw0_1_1_8_calc (j : Fin 31) : taylorWaveBox 0 1 1 8 j = tw0_1_1_8 j := by
  revert j
  decide +kernel
lemma tw0_1_1_9_calc (j : Fin 31) : taylorWaveBox 0 1 1 9 j = tw0_1_1_9 j := by
  revert j
  decide +kernel
lemma tw0_1_1_10_calc (j : Fin 31) : taylorWaveBox 0 1 1 10 j = tw0_1_1_10 j := by
  revert j
  decide +kernel
lemma tw0_1_1_11_calc (j : Fin 31) : taylorWaveBox 0 1 1 11 j = tw0_1_1_11 j := by
  revert j
  decide +kernel
lemma tw0_1_1_12_calc (j : Fin 31) : taylorWaveBox 0 1 1 12 j = tw0_1_1_12 j := by
  revert j
  decide +kernel
lemma tw0_1_1_13_calc (j : Fin 31) : taylorWaveBox 0 1 1 13 j = tw0_1_1_13 j := by
  revert j
  decide +kernel
lemma tw0_1_1_14_calc (j : Fin 31) : taylorWaveBox 0 1 1 14 j = tw0_1_1_14 j := by
  revert j
  decide +kernel
lemma tw0_1_1_15_calc (j : Fin 31) : taylorWaveBox 0 1 1 15 j = tw0_1_1_15 j := by
  revert j
  decide +kernel
lemma tw0_1_1_16_calc (j : Fin 31) : taylorWaveBox 0 1 1 16 j = tw0_1_1_16 j := by
  revert j
  decide +kernel
lemma tw0_1_1_17_calc (j : Fin 31) : taylorWaveBox 0 1 1 17 j = tw0_1_1_17 j := by
  revert j
  decide +kernel
lemma tw0_1_1_18_calc (j : Fin 31) : taylorWaveBox 0 1 1 18 j = tw0_1_1_18 j := by
  revert j
  decide +kernel
lemma tw0_1_1_19_calc (j : Fin 31) : taylorWaveBox 0 1 1 19 j = tw0_1_1_19 j := by
  revert j
  decide +kernel
lemma tw0_1_1_20_calc (j : Fin 31) : taylorWaveBox 0 1 1 20 j = tw0_1_1_20 j := by
  revert j
  decide +kernel

end AtomicTriangular.FiniteCertificate
end

end OAI
end

section
-- module Solutions.OAIQ262_TG.Triangular_Taylor_TaylorWave012
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw0_1_2_0_calc (j : Fin 31) : taylorWaveBox 0 1 2 0 j = tw0_1_2_0 j := by
  revert j
  decide +kernel
lemma tw0_1_2_10_calc (j : Fin 31) : taylorWaveBox 0 1 2 10 j = tw0_1_2_10 j := by
  revert j
  decide +kernel
lemma tw0_1_2_11_calc (j : Fin 31) : taylorWaveBox 0 1 2 11 j = tw0_1_2_11 j := by
  revert j
  decide +kernel

end AtomicTriangular.FiniteCertificate
end

end OAI
end

section
-- module Solutions.OAIQ262_TG.Triangular_Taylor_TaylorWave013
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw0_1_3_19_calc (j : Fin 31) : taylorWaveBox 0 1 3 19 j = tw0_1_3_19 j := by
  revert j
  decide +kernel

end AtomicTriangular.FiniteCertificate
end

end OAI
end


