-- Prove2me | solution 1 for UpperTheory.G2.RowLab.Hyp.eq_zero_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:27:53.359202+00:00
-- url     : https://prove2.me/submissions/df8b2f2a-95b2-45dc-b325-c5d4394b23a1

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Formalism_LocalToGlobal_CharacterGerms_SelfConjugateRowData
import Definitions.hex_c4.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieLab
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_7a.hex_14.Def_Formalism_LocalToGlobal_CharacterGerms_RestNonneg
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_4c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsMulInvolutionAddOneMemPow
import Definitions.hex_cd.hex_d4.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowLab
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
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
theorem _root_.solution {a : C} (h : ∀ n : ℕ, V.Ge n a) : a = 0 := by
  by_contra h0
  have h1 : V.v a ≠ ⊤ := by rwa [Ne, AddValuation.top_iff]
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h1
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have h2 := h n
  unfold VF.Ge at h2
  rw [← ht] at h2
  exact absurd (by exact_mod_cast h2 : (n : ℝ) ≤ t) (not_le.mpr hn)
end UpperTheory.G2.RowLab.Hyp
