-- Prove2me | solution 1 for GlobalTheory.LineNorm.Add.GivenBy.tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:22:13.05948+00:00
-- url     : https://prove2.me/submissions/0b1c6f69-7909-486c-ada9-8cd2f039e9f1

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_70.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPow
import Definitions.hex_53.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelAdd
import Theorems.hex_a2.hex_43.Thm_GlobalTheory_LineNorm_Add_presents_tens
import Theorems.hex_0b.hex_cb.Thm_GlobalTheory_LineNorm_Add_unitAt_quot
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_c6.hex_f9.Thm_GlobalTheory_TrueGeo_OfModel_valAt_mul
import Theorems.hex_3f.hex_07.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_mul
import Theorems.hex_63.hex_92.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_ne_zero
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.LineNorm
open GlobalTheory GlobalTheory.LineNorm GlobalTheory.LineNorm.Add
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {Δ Δ' : Y.Dv} {t t' : Y.X → Y.Fnˣ} {φ φ' : PtFn Y}
namespace GlobalTheory.LineNorm.Add
namespace GivenBy
theorem _root_.solution {M : GlobalTheory.TrueGeo.Model Y} {L L' : LB M.X} {m : ℕ} (ht : ∀ y, Δ.IsEqn y (t y))
    (ht' : ∀ y, Δ'.IsEqn y (t' y)) (h : GivenBy Δ t φ M L m) (h' : GivenBy Δ' t' φ' M L' m) :
    GivenBy (Δ + Δ') (fun y => t y * t' y) (fun v e y => φ v e y + φ' v e y) M (CechPic.tens L L') m := by
  obtain ⟨r, hL, hr, h⟩ := h
  obtain ⟨r', hL', hr', h'⟩ := h'
  refine ⟨fun i => r (fun _ => (i PUnit.unit).1) * r' fun _ => (i PUnit.unit).2, CechPic.isLB_tens hL hL', ?_,
    fun v e y yt i hy hi => ?_⟩
  · rw [nsmul_add]; exact presents_tens hL hL' M.j hr hr'
  have hi₁ : ⊤ ≤ yt ⁻¹ᵁ L.U (i PUnit.unit).1 := fun x hx => (hi hx).1
  have hi₂ : ⊤ ≤ yt ⁻¹ᵁ L'.U (i PUnit.unit).2 := fun x hx => (hi hx).2
  have h₁ := h v e y yt (fun _ => (i PUnit.unit).1) hy hi₁
  have h₂ := h' v e y yt (fun _ => (i PUnit.unit).2) hy hi₂
  have u₁ := unitAt_quot (i := fun _ => (i PUnit.unit).1) ht hr hy hi₁
  have u₂ := unitAt_quot (i := fun _ => (i PUnit.unit).2) ht' hr' hy hi₂
  rw [mul_inv, mul_pow, mul_mul_mul_comm, Units.val_mul, SmallSec.valAt_mul u₁.regAt u₂.regAt, map_mul,
    Real.log_mul (e.w.pos (SmallSec.valAt_ne_zero u₁)).ne' (e.w.pos (SmallSec.valAt_ne_zero u₂)).ne', ← h₁, ← h₂,
    mul_add]
end GivenBy
end GlobalTheory.LineNorm.Add
