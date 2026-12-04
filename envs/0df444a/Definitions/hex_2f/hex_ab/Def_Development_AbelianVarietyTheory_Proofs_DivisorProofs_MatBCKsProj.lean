-- Prove2me | Definitions.hex_2f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatBCKsProj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatBCKsProj
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T05:34:47.227727+00:00
-- url     : https://prove2.me/theorems/2fab5973-cda7-500d-b941-4ed764f4b636
-- title:
--   Mat BCKs Proj
-- statement:
--   Definitions and structural lemmas for Mat BCKs Proj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatBCKsProj.lean

import Mathlib
import Definitions.hex_c7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HxiTZeroComb
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_0e.hex_6c.Thm_GlobalTheory_KS_opT_zero_comb
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.KS.opT_zero_comb
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.KS.Leray
open AlgebraicGeometry CategoryTheory Limits
def fibMap {X Y T : Scheme.{0}} (f : Y ⟶ X) (x : T ⟶ X) (u : Y ⟶ Y) (hu : u ≫ f = f) : pullback f x ⟶ pullback f x :=
  pullback.map f x f x u (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hu]) (by simp)
variable {S B B' : Scheme.{0}}
def ksProj (A : Over S) (m : ℕ) (p : S ⟶ B) (b : B' ⟶ B) : ksBC A m p b ⟶ pullback p b :=
  pullback.map _ _ _ _ (pow A m).hom (𝟙 _) (𝟙 _) (by simp) (by simp)
end GlobalTheory.KS.Leray


