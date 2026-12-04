-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.isBoundedUnder_norm_primeSum_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:51:26.625113+00:00
-- url     : https://prove2.me/submissions/3776cb3c-572e-482f-881e-f60b39d11331

import Mathlib
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
import Theorems.hex_f6.hex_b4.Thm_GroundTheory_Global_HeckeCharacter_isBoundedUnder_norm_primeSum
import Theorems.hex_7c.hex_38.Thm_GroundTheory_Global_HeckeCharacter_not_exists_cpow_of_pow_eq_one
import Theorems.hex_74.hex_a5.Thm_GroundTheory_Global_HeckeCharacter_exists_tendsto_LFunction_of_not_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Complex Topology Filter Set
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {n : ℕ} (hn : n ≠ 0) (hχn : χ ^ n = 1)
    (hχ : χ ≠ 1) : IsBoundedUnder (· ≤ ·) (𝓝[>] 1) fun s ↦ ‖χ.primeSum s‖ := by
  obtain ⟨L₁, hL₁, hL⟩ :=
    χ.exists_tendsto_LFunction_of_not_exists (χ.not_exists_cpow_of_pow_eq_one hn hχn hχ)
  exact χ.isBoundedUnder_norm_primeSum hL₁ hL
end GroundTheory.Global.HeckeCharacter
