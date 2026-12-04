-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAEval.eq_zero_of_forall_mem_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:21:48.333655+00:00
-- url     : https://prove2.me/submissions/33fc33da-1e8e-4901-b70c-531f0a193ca0

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Theorems.hex_e1.hex_e7.Thm_P2M_GroundTheory_PAdicHodge_WAEval_mult__Ext_pow_mul_8a254b32be76
import Theorems.hex_97.hex_26.Thm_GroundTheory_PAdicHodge_TeichLift_mult_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAEval
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace IsPerfectoidField Laurent
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔍" => RingHom.ker (fontaineThetaInvertP (normInteger ℂ_[p]) p)
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
variable {ρ : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.WAEval
theorem _root_.solution (hρ : (p : ℝ)⁻¹ < ρ) {x : (𝓣).RobbaExt ρ}
    (h : ∀ m : ℕ, x ∈ Ideal.span {(𝓣).ξExt (xi p) ρ} ^ m) : x = 0 := by
  by_contra hx
  set k := (𝓣).mult x ((𝓣).ptRad (xi p)) with hk
  have hm := h (k.toNat + 1)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hm
  obtain ⟨y, hy⟩ := hm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hy
    exact hx hy.symm
  have h1 := mult_ξExt_pow_mul hρ (k.toNat + 1) hy0
  rw [mul_comm, hy, ← hk] at h1
  have hk0 : 0 ≤ k := (𝓣).mult_nonneg x _
  have hy1 := (𝓣).mult_nonneg y ((𝓣).ptRad (xi p))
  push_cast at h1
  omega
end GroundTheory.PAdicHodge.WAEval
