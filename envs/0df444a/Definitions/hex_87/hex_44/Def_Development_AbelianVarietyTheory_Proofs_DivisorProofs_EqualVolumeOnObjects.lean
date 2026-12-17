-- Prove2me | Definitions.hex_87.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualVolumeOnObjects
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualVolumeOnObjects
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:19:19.779927+00:00
-- url     : https://prove2.me/theorems/87442c51-e07d-5078-88f4-efa1f9c9c031
-- title:
--   Equal Volume On Objects
-- statement:
--   Definitions and structural lemmas for Equal Volume On Objects, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqualVolumeOnObjects.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_cb.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationComponentsCovolumeEqStatement
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_e6.hex_c2.Thm_GlobalTheory_KS_InvField_aux
import Theorems.hex_94.hex_54.Thm_GlobalTheory_ModelSum_rank_eq
import Theorems.hex_68.hex_06.Thm_GlobalTheory_SatLin_aux
import Theorems.hex_25.hex_45.Thm_GlobalTheory_T_complexUniformisation_components_covolume_eq
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
namespace GlobalTheory.EqVolObj
theorem w_eq_covol {D : D7} {O : Setup D} {A : SlopeTestRemainingChoices O.Y} {T : Real0 O.Y} {H : Ht O.Y} (h : O.Reads A T H)
    (c : O.s.Comp) : A.w c = GlobalTheory.TrueCx.covol ((O.s.U O.κ.σ₀).X c) := by
  rw [h.aux.w]
  rfl
theorem eqVol_onObj : Hypotheses2 → HypothesesH → OnObj fun _ _ A _ _ _ => EqVol A := by
  intro _ _ D O _ _ A T H h c c'
  have hp : 1 ≤ O.S.Dw.p := by have := O.S.p_eq; have := O.indef; omega
  have hq : 1 ≤ O.S.Dw.q := by have := O.S.rank_eq; have := O.S.p_eq; have := O.indef; omega
  rw [w_eq_covol h c, w_eq_covol h c']
  exact GlobalTheory.T.complexUniformisation_components_covolume_eq _ _ _ _ _ _ _ _ (O.s.U O.κ.σ₀) (GlobalTheory.ShFam.Lv.good_σ₀ O.κ) O.s.isUnf O.κ.good hp hq c c'
example : Hypotheses2 → HypothesesH → OnObj fun _ _ A _ _ _ => EqVol A := eqVol_onObj
end GlobalTheory.EqVolObj


