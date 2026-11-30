-- Prove2me | solution 1 for UpperTheory.G2.RowLab.Hyp.exists_pow_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:27:57.522529+00:00
-- url     : https://prove2.me/submissions/f0ae89eb-c0ea-43c2-9d85-4b27a6d4abcb

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Formalism_LocalToGlobal_CharacterGerms_SelfConjugateRowData
import Definitions.hex_c4.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieLab
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_7a.hex_14.Def_Formalism_LocalToGlobal_CharacterGerms_RestNonneg
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_4c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsMulInvolutionAddOneMemPow
import Definitions.hex_cd.hex_d4.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowLab
import Theorems.hex_88.hex_a5.Thm_UpperTheory_G2_RowLab_Hyp_ge_pow_mul
import Theorems.hex_95.hex_5c.Thm_Formalism_BaseCaseIdentities_OrdGE_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_8d.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mono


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
theorem _root_.solution {a : C} (ha : V.MM a) : ∃ n : ℕ, V.Ge 1 (a ^ n) := by
  obtain ⟨w, hw, hwa⟩ : ∃ w : ℝ, 0 < w ∧ V.Ge w a := by
    unfold VF.MM at ha
    unfold VF.Ge
    induction hv : V.v a using WithTop.recTopCoe with
    | top => exact ⟨1, one_pos, le_top⟩
    | coe t =>
      rw [hv] at ha
      exact ⟨t, by exact_mod_cast ha, le_rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / w)
  exact ⟨n, (ge_pow_mul hwa n).mono ((div_le_iff₀ hw).mp hn)⟩
end UpperTheory.G2.RowLab.Hyp
