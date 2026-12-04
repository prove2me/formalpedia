-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.inv_one_add_mul_pow_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:17:31.440812+00:00
-- url     : https://prove2.me/submissions/649f03ae-846a-4ffc-b367-81891a955fa2

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {ρ w c : ℝ} (hρ : 1 ≤ ρ) (hc : 0 < c) (hw : c ≤ w)
    (M M' : ℕ) : ((1 + ρ * w) ^ (M + M'))⁻¹ ≤ ((ρ * c) ^ M')⁻¹ * ((1 + w) ^ M)⁻¹ := by
  have hw0 : 0 ≤ w := hc.le.trans hw
  have h1 : 1 + w ≤ 1 + ρ * w := by nlinarith
  have h2 : ρ * c ≤ 1 + ρ * w := by nlinarith
  have hρc : 0 < ρ * c := mul_pos (zero_lt_one.trans_le hρ) hc
  rw [pow_add, mul_inv, mul_comm]
  exact mul_le_mul (inv_anti₀ (pow_pos hρc M') (pow_le_pow_left₀ hρc.le h2 M'))
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 M)) (by positivity)
    (by positivity)
end GroundTheory.Automorphic.GJGlobal
