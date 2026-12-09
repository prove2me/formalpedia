-- Prove2me | solution 1 for Formalism.L2.Col.tud_f_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T00:05:22.217506+00:00
-- url     : https://prove2.me/submissions/8ad2c6a2-3590-4d83-813d-7c9d7dab0867

import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_04.hex_d2.Def_Formalism_LocalToGlobal_Columns_TiedUpDnB
import Theorems.hex_05.hex_b5.Thm_Formalism_L2_Col_modP_mk_rep
import Theorems.hex_4d.hex_7a.Thm_Formalism_L2_DIV_mk_rep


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
open Formalism.L2.DIV (Pl)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
omit [Algebra F E]
namespace Formalism.L2.Col
theorem _root_.solution (d : DecoSet E n ST SG) (P : ST) {x : d.lv P} (hx : d.fv P x = 1) : d.1.f P (modP.rep x) = 1 := by
  rw [← d.fv_mk P ⟨modP.rep x, modP.rep_mem x⟩, modP.mk_rep, hx]
end Formalism.L2.Col
