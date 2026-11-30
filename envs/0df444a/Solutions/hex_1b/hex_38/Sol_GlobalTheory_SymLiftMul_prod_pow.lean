-- Prove2me | solution 1 for GlobalTheory.SymLiftMul.prod_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:33:58.609605+00:00
-- url     : https://prove2.me/submissions/d755d9fc-2994-461e-8ee9-1971cf5ba392

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_75.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalSymLiftMulOdd
import Theorems.hex_0d.hex_14.Thm_GlobalTheory_SymLiftMul_comm_pow
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SymLiftMul
variable {G U : Type} [CommGroup G] [CommGroup U] {a b : G} {fa fb fc ν : G → U} {ρ ε : U}
namespace GlobalTheory.SymLiftMul
theorem _root_.solution (hm : ∀ y, fa y * fb (a * y) = ρ * fc y) (hc : ∀ y, fa y * fb (a * y) = fb y * fa (b * y) * ρ ^ 2)
    (m : ℕ) (y : G) : ρ ^ (m * m) * ∏ j ∈ Finset.range m, fc ((a * b) ^ j * y) =
      (∏ j ∈ Finset.range m, fa (a ^ j * y)) * ∏ j ∈ Finset.range m, fb (b ^ j * (a ^ m * y)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have key := comm_pow hc m (a ^ m * y)
    have h1 := hm (b ^ m * (a ^ m * y))
    have e1 : (a * b) ^ m * y = b ^ m * (a ^ m * y) := by rw [mul_pow]; ac_rfl
    have e2 : a * (b ^ m * (a ^ m * y)) = b ^ m * (a ^ (m + 1) * y) := by rw [pow_succ]; ac_rfl
    have e3 : a * (a ^ m * y) = a ^ (m + 1) * y := by rw [pow_succ]; ac_rfl
    have ep : ρ ^ ((m + 1) * (m + 1)) = ρ ^ (m * m) * (ρ ^ 2) ^ m * ρ := by
      rw [← pow_mul, ← pow_add, ← pow_succ]; congr 1; ring
    rw [e2] at h1
    rw [e3] at key
    simp only [Finset.prod_range_succ]
    rw [e1, ep]
    calc ρ ^ (m * m) * (ρ ^ 2) ^ m * ρ * ((∏ j ∈ Finset.range m, fc ((a * b) ^ j * y)) * fc (b ^ m * (a ^ m * y)))
        = (ρ ^ (m * m) * ∏ j ∈ Finset.range m, fc ((a * b) ^ j * y)) * (ρ ^ 2) ^ m *
            (ρ * fc (b ^ m * (a ^ m * y))) := by ac_rfl
      _ = (∏ j ∈ Finset.range m, fa (a ^ j * y)) * (∏ j ∈ Finset.range m, fb (b ^ j * (a ^ m * y))) * (ρ ^ 2) ^ m *
            (fa (b ^ m * (a ^ m * y)) * fb (b ^ m * (a ^ (m + 1) * y))) := by rw [ih, ← h1]
      _ = (∏ j ∈ Finset.range m, fa (a ^ j * y)) * ((ρ ^ 2) ^ m * (∏ j ∈ Finset.range m, fb (b ^ j * (a ^ m * y))) *
            fa (b ^ m * (a ^ m * y))) * fb (b ^ m * (a ^ (m + 1) * y)) := by ac_rfl
      _ = (∏ j ∈ Finset.range m, fa (a ^ j * y)) * fa (a ^ m * y) *
            ((∏ j ∈ Finset.range m, fb (b ^ j * (a ^ (m + 1) * y))) * fb (b ^ m * (a ^ (m + 1) * y))) := by
          rw [← key]; ac_rfl
end GlobalTheory.SymLiftMul
