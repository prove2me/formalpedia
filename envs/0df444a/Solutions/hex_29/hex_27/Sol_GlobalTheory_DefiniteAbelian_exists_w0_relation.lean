-- Prove2me | solution 1 for GlobalTheory.DefiniteAbelian.exists_w0_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:46:52.009424+00:00
-- url     : https://prove2.me/submissions/406d3df2-fce5-4265-ba01-5bcc366034d4

import Mathlib
import Definitions.hex_16.hex_65.Def_Formalism_SharpRestriction_AbelianModels_AbelianLocalSystemsExist
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffHasMultiplicities
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_5f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SubsingletonOfScalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefiniteAbelian
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {O : Type} [CommRing O]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.DefiniteAbelian
theorem _root_.solution (H : Host E) : ∃ m : ℕ, 4 * m = 1 + H.d ∧ H.w0 * H.w0 + m = H.w0 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 4 * m = 1 + H.d := ⟨(1 + H.d) / 4, by have := H.d_mod; omega⟩
  refine ⟨m, hm, mul_left_cancel₀ (show (4 : 𝓞 E) ≠ 0 by norm_num) ?_⟩
  have hm' : (4 : 𝓞 E) * m = 1 + H.d := by exact_mod_cast hm
  linear_combination (2 * H.w0 + H.rt - 1) * H.two_weight_eq_one_add_root + H.rt_sq + hm'
end GlobalTheory.DefiniteAbelian
