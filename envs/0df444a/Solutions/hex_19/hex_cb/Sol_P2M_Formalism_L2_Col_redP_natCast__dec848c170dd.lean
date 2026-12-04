-- Prove2me | solution 1 for P2M_Formalism_L2_Col_redP_natCast__dec848c170dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:39:49.17599+00:00
-- url     : https://prove2.me/submissions/676b8752-c944-4884-a732-1ca5ccdf18aa

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (i : ℕ) : redP P (i : E) = ((i : ℕ) : 𝓞 E ⧸ P.asIdeal) := by
  have h := reduction_coe P ((i : ℕ) : 𝓞 E)
  rwa [map_natCast, map_natCast] at h
end Formalism.L2.Col
