-- Prove2me | solution 1 for Formalism.L2.G.Model.rel_divPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:07:40.370194+00:00
-- url     : https://prove2.me/submissions/88da47d6-5e23-4da4-ba33-00e223383cb7

import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Theorems.hex_1a.hex_f6.Thm_Formalism_L2_G_Model_rel_EV
import Theorems.hex_c3.hex_b1.Thm_Formalism_L2_G_Model_rel_smul
import Theorems.hex_d8.hex_37.Thm_Formalism_L2_G_Model_rel_pow
import Theorems.hex_18.hex_0e.Thm_Formalism_L2_G_Model_sw_pow_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable (K : Type) [Field K] (k : ℕ) (ν : Fin k → ℕ)
variable {K k ν}
namespace Formalism.L2.G.Model
theorem _root_.solution [CharZero K] (a b : Fin k) (hab : a ≠ b) (j : ℕ) :
    Rel (divPowE (EV K k ν) a b j) (rowDivL K a b j) := by
  intro x
  have h1 : Rel (divPowE (EV K k ν) a b j) (((j.factorial : K)⁻¹) • (DL K a b) ^ j) :=
    rel_smul _ (rel_pow (rel_EV a b) j)
  rw [h1 x, LinearMap.smul_apply, ← sw_pow_ne K a b hab, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast j.factorial_ne_zero), one_smul]
  rfl
end Formalism.L2.G.Model
