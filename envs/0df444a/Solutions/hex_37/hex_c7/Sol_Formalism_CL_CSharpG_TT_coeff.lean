-- Prove2me | solution 1 for Formalism.CL.CSharpG.TT_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:50:37.802982+00:00
-- url     : https://prove2.me/submissions/8defaecf-00ad-44b1-9e94-44bf61741326

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSharpG
theorem _root_.solution (g b : ℕ) :
    coeff b (TT p g) = if b = p ^ (g + 1) then (p:ℚ_[p])⁻¹ else 0 := coeff_C_mul_X_pow _ _ _
end Formalism.CL.CSharpG
