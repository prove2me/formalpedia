-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.OActSelf.actCv_sg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:53:55.905791+00:00
-- url     : https://prove2.me/submissions/966c9bc7-2094-45f8-83fd-93805c89a506

import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct
import Definitions.hex_a9.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelf
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
import Theorems.hex_2f.hex_7a.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_cc_sgP
import Theorems.hex_c9.hex_36.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_actCv_comp
import Theorems.hex_7f.hex_32.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_along_Cmul
import Theorems.hex_74.hex_35.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_along_sub
import Theorems.hex_3c.hex_4b.Thm_Formalism_L2_FormalSeriesBounds_OActSg_sg_act
import Theorems.hex_91.hex_ed.Thm_Formalism_L2_FormalSeriesBounds_OAct_integralSeries_uncurry_one
import Theorems.hex_86.hex_8c.Thm_Formalism_L2_FormalSeriesBounds_OAct_sgP_smul
import Theorems.hex_cd.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_OAct_uncurry_C_mul
import Theorems.hex_ee.hex_ab.Thm_Formalism_L2_FormalSeriesBounds_OAct_uncurry_sub
import Theorems.hex_72.hex_94.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_constantCoeff_ev
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero
import Theorems.hex_72.hex_80.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_uncurry
import Theorems.hex_57.hex_13.Thm_Formalism_L2_FormalSeriesBounds_intS_ps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.OActSelf
open PartialDerivEval LogEx OActLog OActSg OAct
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
variable (Y : FBChart C V O dd) (β : O) {γ : Fin dd → PowerSeries C} (hγ : IsCv V γ)
include hγ
namespace Formalism.L2.FormalSeriesBounds.OActSelf
theorem _root_.solution (v : Fin dd → C) (hv : ∀ i, V.Ge 0 (v i)) (e : C)
    (he : linAct (Y.B.A.act (star β)) v = e • v) :
    ∃ Δ : PowerSeries C, PowerSeries.constantCoeff Δ = 0 ∧ (∀ n, V.Ge 0 (PowerSeries.coeff n Δ)) ∧
      alongCv (actCv Y β γ) (un1 (Y.sgP v)) = e • alongCv γ (un1 (Y.sgP v)) + Δ := by
  refine ⟨alongCv γ (un1 (ev (n := 1) ![Y.B.A.act β] (Y.sgP v) - Y.sgP (linAct (Y.B.A.act (star β)) v))), ?_, ?_, ?_⟩
  · refine constantCoeff_subst_zero (fun j => (hγ j).1) ?_
    rw [constantCoeff_uncurry, map_sub, constantCoeff_ev (z0_1 _ (Y.B.A.const β)), cc_sgP, cc_sgP, sub_zero]
  · exact intS_ps.1 (IntS.subst (fun j => (hγ j).1) (fun j => intS_ps.2 (hγ j).2) (integralSeries_uncurry_one (sg_act Y β v hv)))
  · rw [actCv_comp Y β hγ, uncurry_sub, along_sub hγ, he, sgP_smul, uncurry_C_mul, along_Cmul hγ]
    abel
end Formalism.L2.FormalSeriesBounds.OActSelf
