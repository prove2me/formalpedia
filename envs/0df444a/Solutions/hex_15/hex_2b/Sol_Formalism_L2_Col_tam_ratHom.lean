-- Prove2me | solution 1 for Formalism.L2.Col.tam_ratHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T00:59:20.405708+00:00
-- url     : https://prove2.me/submissions/89e539cd-956c-4272-a423-33323a5c8b98

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Theorems.hex_44.hex_d4.Thm_Formalism_L2_Col_tud_ufGL_ratHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
omit [NeZero n]
namespace Formalism.L2.Col
theorem _root_.solution (g : UF E n) : ratHom hc n ⟨ufGL E n g, tam_ufGL_mem hc n g⟩ = g := by
  obtain ⟨γ, rfl⟩ := (ratHom_bijective hc n).2 g
  congr 1
  exact Subtype.ext (tud_ufGL_ratHom hc n γ)
end Formalism.L2.Col
