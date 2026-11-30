-- Prove2me | Definitions.hex_5c.hex_20.Def_OAIQ262T207
-- name    : OAIQ262T207
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-11T18:36:12.401782+00:00
-- url     : https://prove2.me/theorems/5c20a516-eaf0-48f0-b650-e8e28fc89467
-- title:
--   Definitions bundle OAIQ262T207 of the split of OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.AtomicTriangular.sharp_gaussian_minorants_with_construction`, carved from OpenAI's openai/math development (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 10 declarations of OpenAI's Lean: 10 theorems.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`Triangular_Taylor_TaylorRows02`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorRows02.lean).
--
--   **Imports.** It imports the bundles `OAIQ262T051`, `OAIQ262T052` and `OAIQ262T161` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ262T262`.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_c5.hex_a4.Def_OAIQ262T051
import Definitions.hex_8e.hex_80.Def_OAIQ262T052
import Definitions.hex_cc.hex_07.Def_OAIQ262T161

section
-- module Solutions.OAIQ262_TG.Triangular_Taylor_TaylorRows02
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_2_1_1_calc (r : Fin 8) : taylorRowBox 0 2 1 1 r = tr0_2_1_1 r := by
  revert r
  decide +kernel
lemma tr0_2_1_2_calc (r : Fin 8) : taylorRowBox 0 2 1 2 r = tr0_2_1_2 r := by
  revert r
  decide +kernel
lemma tr0_2_1_3_calc (r : Fin 8) : taylorRowBox 0 2 1 3 r = tr0_2_1_3 r := by
  revert r
  decide +kernel
lemma tr0_2_1_4_calc (r : Fin 8) : taylorRowBox 0 2 1 4 r = tr0_2_1_4 r := by
  revert r
  decide +kernel
lemma tr0_2_1_5_calc (r : Fin 8) : taylorRowBox 0 2 1 5 r = tr0_2_1_5 r := by
  revert r
  decide +kernel
lemma tr0_2_1_6_calc (r : Fin 8) : taylorRowBox 0 2 1 6 r = tr0_2_1_6 r := by
  revert r
  decide +kernel
lemma tr0_2_1_7_calc (r : Fin 8) : taylorRowBox 0 2 1 7 r = tr0_2_1_7 r := by
  revert r
  decide +kernel
lemma tr0_2_1_18_calc (r : Fin 8) : taylorRowBox 0 2 1 18 r = tr0_2_1_18 r := by
  revert r
  decide +kernel
lemma tr0_2_1_19_calc (r : Fin 8) : taylorRowBox 0 2 1 19 r = tr0_2_1_19 r := by
  revert r
  decide +kernel
lemma tr0_2_1_20_calc (r : Fin 8) : taylorRowBox 0 2 1 20 r = tr0_2_1_20 r := by
  revert r
  decide +kernel
end AtomicTriangular.FiniteCertificate
end

end OAI
end


