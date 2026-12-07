-- Prove2me | Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T19:16:31.69031+00:00
-- url     : https://prove2.me/theorems/3d13934c-d1ff-5d44-b54f-42717ea18f76
-- title:
--   Is Pos Frame Quot In
-- statement:
--   Definitions and structural lemmas for Is Pos Frame Quot In, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPosFrameQuotIn.lean

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_sub
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_8d.hex_0a.Thm_GlobalTheory_ProjVar_Var_HasVal_sub
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub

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
open Set Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open GlobalTheory.GoodMetric (coordVec)
open Filter Topology
open scoped ContDiff ComplexOrder
namespace GlobalTheory.SecForm
def ofValuesTwo {n : ℕ} (Ψ : V n → V n → V n → V n → ℂ) : Ev n :=
  (1 / 4 : ℂ) • ∑ a, ∑ b, ∑ c, ∑ d,
    Ψ (coordVec a) (coordVec b) (coordVec c) (coordVec d) • (sym (a, b) * sym (c, d))
variable {M : Type} [TopologicalSpace M] {n : ℕ} {A : HolAtlas M n}
def midIn (T : HermSeq A 1 1) (a : T.κ) (i : A.ι) (v : V n) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  T.mid a ((A.e i).symm v)
def subIn (T : HermSeq A 1 1) (a : T.κ) (i : A.ι) (v : V n) : Matrix (Fin 1) (Fin 1) ℂ :=
  T.sub a ((A.e i).symm v)
def quotIn (T : HermSeq A 1 1) (a : T.κ) (i : A.ι) (v : V n) : Matrix (Fin 1) (Fin 1) ℂ :=
  T.quot a ((A.e i).symm v)
def potS (T : HermSeq A 1 1) (a : T.κ) (y : M) : ℝ :=
  Real.log ((T.sub a y 0 0).re / (T.mid a y (.inl 0) (.inl 0)).re)
def potQ (T : HermSeq A 1 1) (a : T.κ) (y : M) : ℝ :=
  Real.log ((T.quot a y 0 0).re / (quotGram (T.mid a y) 0 0).re)
def locForm (T : HermSeq A 1 1) (a : T.κ) (i : A.ι) (v ξ η : V n) : ℂ :=
  extTrace (midIn T a i) v ξ η + (potS T a ((A.e i).symm v) : ℂ) * chernOne (quotIn T a i) v ξ η +
    (potQ T a ((A.e i).symm v) : ℂ) * chernOne (fun w => subGram (midIn T a i w)) v ξ η
def frm (T : HermSeq A 1 1) (y : M) : T.κ := (T.cover y).choose
def secForm (T : HermSeq A 1 1) : A.Fld := fun x => (ofValues (locForm T (frm T x.pt) x.1.1 x.crd) : Alt n)
variable (T : HermSeq A 1 1) (a b : T.κ) (i : A.ι)
def chartSet : Set (V n) := (A.e i).target ∩ (A.e i).symm ⁻¹' T.U a
def gIn (v : V n) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := T.g a b ((A.e i).symm v)
end GlobalTheory.SecForm


