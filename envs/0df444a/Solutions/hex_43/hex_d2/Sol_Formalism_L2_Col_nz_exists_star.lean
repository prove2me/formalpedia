-- Prove2me | solution 1 for Formalism.L2.Col.nz_exists_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:23:58.961198+00:00
-- url     : https://prove2.me/submissions/2057ea39-045c-47c5-b3d2-5a6c45f25c82

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa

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
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col
theorem _root_.solution (z : 𝓞 E) : ∃ z' : 𝓞 E, ((z' : 𝓞 E) : E) = star ((z : 𝓞 E) : E) := by
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp (star_coe_mem_one z)
  exact ⟨r, hr⟩
end Formalism.L2.Col
