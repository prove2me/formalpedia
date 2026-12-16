-- Prove2me | solution 1 for GlobalTheory.LineNorm.Add.GivenBy.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:22:51.998883+00:00
-- url     : https://prove2.me/submissions/7a85ac6b-e190-43ef-ae1a-99312d6cc8a2

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_70.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPow
import Definitions.hex_53.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelAdd
import Theorems.hex_0b.hex_cb.Thm_GlobalTheory_LineNorm_Add_unitAt_quot
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_dd.hex_81.Thm_GlobalTheory_SharpAdjoint_isLB_linComb
import Theorems.hex_1d.hex_d8.Thm_GlobalTheory_TrueGeo_InducedPow_presents_pow
import Theorems.hex_31.hex_9e.Thm_GlobalTheory_TrueGeo_InducedPow_valAt_pow
import Theorems.hex_24.hex_d1.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_pow
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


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
theorem _root_.solution {M : GlobalTheory.TrueGeo.Model Y} {L : LB M.X} {m : ℕ} (ht : ∀ y, Δ.IsEqn y (t y))
    (h : GivenBy Δ t φ M L m) (n : ℕ) : GivenBy Δ t φ M (lbPow L n) (m * n) := by
  obtain ⟨r, hL, hr, h⟩ := h
  have hr' := InducedPow.presents_pow L M.j n hL hr
  refine ⟨fun i => r (fun _ => i PUnit.unit PUnit.unit) ^ n, LB.isLB_linComb hL _ _, ?_,
    fun v e y yt i hy hi => ?_⟩
  · rw [mul_nsmul]; exact hr'
  have hi' : ⊤ ≤ yt ⁻¹ᵁ L.U (i PUnit.unit PUnit.unit) := fun x hx => Set.mem_iInter.1 (hi hx) PUnit.unit
  have h₁ := h v e y yt (fun _ => i PUnit.unit PUnit.unit) hy hi'
  have hu := (unitAt_quot (i := fun _ => i PUnit.unit PUnit.unit) ht hr hy hi').regAt
  rw [pow_mul, ← mul_pow, Units.val_pow_eq_pow_val, SmallSec.valAt_pow hu, map_pow, Real.log_pow, ← h₁]
  push_cast
  ring
end GivenBy
end GlobalTheory.LineNorm.Add
