-- Prove2me | solution 1 for GlobalTheory.TrueGeo.BddFin.nrmFin_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:49:55.991959+00:00
-- url     : https://prove2.me/submissions/3939c7be-a322-44d4-b9fc-e3f1c1efa4d9

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuativeExtensionPoint
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundAffine
import Theorems.hex_c8.hex_79.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_nsmul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_6c.hex_f1.Thm_GlobalTheory_ChowHt_IsChowFormCycle_nsmul
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_ee.hex_70.Thm_GlobalTheory_ProjVar_Var_nef_nsmul
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_9c.hex_b2.Thm_GlobalTheory_TrueGeo_Base_isEqn_eqn
import Theorems.hex_93.hex_cc.Thm_GlobalTheory_TrueGeo_SmallSec_mul_pow_eq
import Theorems.hex_87.hex_4d.Thm_GlobalTheory_TrueGeo_SmallSec_regAt_pow
import Theorems.hex_3f.hex_b6.Thm_GlobalTheory_TrueGeo_SmallSec_unitAt_quot
import Theorems.hex_3f.hex_07.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_mul
import Theorems.hex_63.hex_92.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_ne_zero
import Theorems.hex_24.hex_d1.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_pow
import Theorems.hex_0d.hex_88.Thm_ReciprocityTheory_Gal_mem_riemannRochSpace_iff_regularAt_everywhere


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.BddFin
open SmallSec
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.TrueGeo.BddFin
theorem _root_.solution {C : CxSt F} {Y : Var F} (A : Adl C Y) {k τ : ℕ} {f : Y.Fn} (hf : f ∈ A.secs τ)
    {v : HeightOneSpectrum (𝓞 F)} (e : Ext v) (y : AlgPt Y) {g : Y.Fnˣ} (hg : (k • A.D).IsEqn (below y.1) g) {c : ℝ}
    (hl : k * A.lg v e y =
      Real.log (e.w (valAt y.1 (((eqn A.D (below y.1))⁻¹ ^ k * g : Y.Fnˣ) : Y.Fn))) - c) :
    A.nrmFin v τ f e y ^ (A.n * k) =
      e.w (valAt y.1 ((f ^ (A.n : ℕ)) ^ k * g ^ τ)) * Real.exp (-(τ * c)) := by
  have hu : A.D.IsEqn _ (eqn A.D (below y.1)) := Base.isEqn_eqn _ _
  have hw := unitAt_quot hu hg
  have hb := ((hu.nsmul τ).regularAt_iff).1 (Var.mem_riemannRochSpace_iff_regularAt_everywhere.1 hf _)
  have hn : ((A.n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast A.n.ne_zero
  rw [Units.val_pow_eq_pow_val] at hb
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] at hl
  have h₁ : ((A.n * k : ℕ) : ℝ) * (τ * A.lg v e y / ((A.n : ℕ) : ℝ)) = τ * (k * A.lg v e y) := by
    push_cast
    field_simp
  rw [Adl.nrmFin, mul_pow, pow_mul, one_div, Real.rpow_inv_natCast_pow (e.w.nonneg _) A.n.ne_zero,
    ← Real.exp_nat_mul, h₁, hl, mul_sub, sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul,
    Real.exp_log (e.w.pos (valAt_ne_zero hw)), mul_pow_eq _ (eqn A.D (below y.1)) g k τ, pow_mul _ τ k, ← mul_pow,
    valAt_mul (regAt_pow hb _) (regAt_pow hw.regAt _), valAt_pow hw.regAt, valAt_pow hb, map_mul, map_pow, map_pow,
    mul_assoc]
end GlobalTheory.TrueGeo.BddFin
