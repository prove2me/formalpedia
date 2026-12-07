-- Prove2me | solution 1 for GlobalTheory.TrueGeo.InducedIsom.w_div_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:04:23.747258+00:00
-- url     : https://prove2.me/submissions/68b49e9c-066d-42ed-ab7b-bc53c3f1c33f

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_99.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatIsom
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_27.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModelFunctionFieldCompatibilityStatement
import Definitions.hex_f2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexPointsLiftModelStatement
import Definitions.hex_b5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularOfValuationBoundedAtPointsStatement
import Definitions.hex_9c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatIsomOfInducedHermitianBundles
import Theorems.hex_8e.hex_e7.Thm_GlobalTheory_TrueGeo_InducedIsom_valAt_ne_zero
import Theorems.hex_c8.hex_79.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_nsmul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_6c.hex_f1.Thm_GlobalTheory_ChowHt_IsChowFormCycle_nsmul
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_ee.hex_70.Thm_GlobalTheory_ProjVar_Var_nef_nsmul
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_c6.hex_f9.Thm_GlobalTheory_TrueGeo_OfModel_valAt_mul
import Theorems.hex_3f.hex_07.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_mul
import Theorems.hex_63.hex_92.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_ne_zero
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.HermIsom Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.InducedIsom
open OfModel
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F}
namespace GlobalTheory.TrueGeo.InducedIsom
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} (e : Ext v) (y : AlgPt Y) {D : Y.Dv} {k : ℕ} {a b : Y.Fnˣ}
    (ha : (k • D).IsEqn (below y.1) a) (hb : (k • D).IsEqn (below y.1) b)
    (h : Real.log (e.w (valAt y.1 (((eqn D (below y.1))⁻¹ ^ k * a : Y.Fnˣ) : Y.Fn))) =
      Real.log (e.w (valAt y.1 (((eqn D (below y.1))⁻¹ ^ k * b : Y.Fnˣ) : Y.Fn)))) :
    e.w (valAt y.1 ((b : Y.Fn) / a)) = 1 := by
  have h₀ : (k • D).IsEqn (below y.1) (eqn D (below y.1) ^ k) :=
    (D.exists_isEqn (below y.1)).choose_spec.nsmul k
  have hu {c : Y.Fnˣ} (hc : (k • D).IsEqn (below y.1) c) :
      UnitAt (below y.1) (((eqn D (below y.1))⁻¹ ^ k * c : Y.Fnˣ) : Y.Fn) := by
    have := h₀.iff_unitAt.1 hc
    rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val, ← Units.val_mul, ← inv_pow] at this
  have e₁ : (((eqn D (below y.1))⁻¹ ^ k * b : Y.Fnˣ) : Y.Fn) =
      (b : Y.Fn) / a * (((eqn D (below y.1))⁻¹ ^ k * a : Y.Fnˣ) : Y.Fn) := by
    rw [Units.val_mul, Units.val_mul, mul_left_comm, div_mul_cancel₀ _ a.ne_zero]
  have pa := e.w.pos (valAt_ne_zero _ (hu ha))
  have pb := e.w.pos (valAt_ne_zero _ (hu hb))
  have e₂ := Real.log_injOn_pos pa pb h
  rw [e₁, valAt_mul _ (ha.iff_unitAt.1 hb).regAt (hu ha).regAt, map_mul] at e₂
  exact mul_right_cancel₀ pa.ne' (e₂.symm.trans (one_mul _).symm)
end GlobalTheory.TrueGeo.InducedIsom
