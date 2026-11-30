-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.CharModel.logNorm_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:56:24.662717+00:00
-- url     : https://prove2.me/submissions/e93f4a99-c55a-4c4a-ab1f-59ebf27b9dd5

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_87.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ValuedAlgebraMapEqOne
import Definitions.hex_31.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_DiagUnitsEqLocalIdele
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Theorems.hex_40.hex_9a.Thm_GlobalTheory_Mem_Chr_CharModel_logInf_one
import Theorems.hex_e3.hex_d9.Thm_GlobalTheory_Mem_Chr_CharModel_idealOf_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.CharModel
variable (F : Type) [Field F] [NumberField F]
variable {F}
namespace GlobalTheory.Mem.Chr.CharModel
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (x : (v.adicCompletion F)ˣ) (n : ℤ)
    (hx : Valued.v (x : v.adicCompletion F) = WithZero.exp (-n)) :
    logNorm F (localIdele F v x) = -(n * Real.log (Ideal.absNorm v.asIdeal : ℕ)) := by
  have h1 : infPart F (localIdele F v x) = 1 := Units.ext rfl
  rw [logNorm, h1, logInf_one, logFin, idealOf_local v x n hx, map_zpow₀, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  rw [Real.log_zpow]; ring
end GlobalTheory.Mem.Chr.CharModel
