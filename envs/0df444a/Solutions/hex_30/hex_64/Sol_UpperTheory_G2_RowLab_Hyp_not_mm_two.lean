-- Prove2me | solution 1 for UpperTheory.G2.RowLab.Hyp.not_mm_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:47:34.766743+00:00
-- url     : https://prove2.me/submissions/3e3cc1d5-7519-4f38-910a-7c6913262038

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Formalism_LocalToGlobal_CharacterGerms_SelfConjugateRowData
import Definitions.hex_c4.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieLab
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_7a.hex_14.Def_Formalism_LocalToGlobal_CharacterGerms_RestNonneg
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_4c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsMulInvolutionAddOneMemPow
import Definitions.hex_cd.hex_d4.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowLab
import Theorems.hex_1c.hex_70.Thm_UpperTheory_G2_RowLab_Hyp_mm_neg
import Theorems.hex_37.hex_1b.Thm_UpperTheory_G2_RowLab_Hyp_not_mm_one
import Theorems.hex_93.hex_85.Thm_UpperTheory_G2_RowLab_Hyp_mm_l
import Theorems.hex_52.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_VF_ge_natCast
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open UpperTheory UpperTheory.G2 UpperTheory.G2.RowLab UpperTheory.G2.RowLab.Hyp
variable {C : Type} [Field C] {V : VF C}
namespace UpperTheory.G2.RowLab.Hyp
theorem _root_.solution (h2 : V.l ≠ 2) : ¬ V.MM (2 : C) := by
  intro h
  obtain ⟨k, hk⟩ := V.l_prime.odd_of_ne_two h2
  have e : (1 : C) = V.l + -((k : C) * 2) := by rw [hk]; push_cast; ring
  exact not_mm_one (V := V) (e ▸ mm_add mm_l (mm_neg (mm_mul (VF.ge_natCast k) h)))
end UpperTheory.G2.RowLab.Hyp
