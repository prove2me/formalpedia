-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.idealSmul_le_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:34:20.294277+00:00
-- url     : https://prove2.me/submissions/ae1a2a3f-8e78-463f-b3cd-96480e0f1013

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_ac.hex_cf.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_idealPow_le_one
import Theorems.hex_a4.hex_67.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_idealSmul_mono_left
import Theorems.hex_2e.hex_e3.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_idealSmul_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K)) K
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (τ : slopeLatticeData.FinPl K →₀ ℤ) (hτ : ∀ w, 0 ≤ τ w) (M : Submodule (𝓞 K) V) :
    HermitianLatticesTheory.idealSmul ((slopeLatticeData.idealPow τ : FI) : Submodule (𝓞 K) K) M ≤ M := by
  have h := idealSmul_mono_left (FractionalIdeal.coe_le_coe.2 (idealPow_le_one τ hτ)) M
  rw [FractionalIdeal.coe_one, slopeLatticeData.idealSmul_one] at h
  exact h
end Formalism.L2.GlobalTheoryTheory.FamRec
