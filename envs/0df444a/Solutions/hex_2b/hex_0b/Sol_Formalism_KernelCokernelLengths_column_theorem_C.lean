-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.column_theorem_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:05:53.989642+00:00
-- url     : https://prove2.me/submissions/23cafba9-0ee1-4917-a7f6-25569d688eac

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_00.hex_49.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ColAssembly
import Definitions.hex_ca.hex_42.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ColThmC
import Theorems.hex_f4.hex_d0.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_column_assembly_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths
namespace Formalism.KernelCokernelLengths
theorem _root_.solution : ColThmC := by
  intro O _ _ _ M _ _ _ _ ℓ P k F gen n r m e e' S cD hn hrk hgen hk hF0 hF hsub hG hN hE
  have h := Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.column_assembly_bound O M ℓ P k F gen m e e' (r * S + 2 * m * cD) hF0 hF hsub hG hN hE
  refine h.trans ?_
  have hAB : Module.finrank O M * e + gen.card * m * e' + (k - gen.card) * (r * S + 2 * m * cD) ≤
      (n + 1) * r * e + 4 * n * m * e' + (3 * n / 2) * (r * S + 2 * m * cD) := by
    gcongr
  gcongr
end Formalism.KernelCokernelLengths
