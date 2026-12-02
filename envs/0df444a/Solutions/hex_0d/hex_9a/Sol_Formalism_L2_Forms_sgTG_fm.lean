-- Prove2me | solution 1 for Formalism.L2.Forms.sgTG_fm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:35:50.628536+00:00
-- url     : https://prove2.me/submissions/1dbb76ea-9721-4b29-aaf5-15bca97dfc48

import Definitions.hex_4b.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwAll
import Definitions.hex_0a.hex_43.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwPGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7}
namespace Formalism.L2.Forms
theorem _root_.solution (u : D.what₂.Word) : sgTG (D.fm u) = sgT u := rfl
end Formalism.L2.Forms
