-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup.tdeg_wv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:58:45.362451+00:00
-- url     : https://prove2.me/submissions/566f43fa-4742-41f9-be9b-e3b8923c2b71

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_83.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialMemExceptionalIdeal
import Definitions.hex_fa.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormInRelativeImage
import Theorems.hex_52.hex_5b.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_tdeg_sub
import Theorems.hex_f7.hex_99.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_tdeg_oneE_inl
import Theorems.hex_19.hex_dd.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_tdeg_oneE_inr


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
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.LaurentD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
theorem _root_.solution (k : Fin d) (e : E n d) : tdeg (wv k e : Gam n d) = if e = Sum.inr k then 1 else 0 := by
  rcases e with l | j
  · simp [wv, tdeg_oneE_inl]
  · by_cases hj : j = k
    · subst hj
      simp [wv, tdeg_oneE_inr]
    · simp [wv, hj, ratE, tdeg_sub, tdeg_oneE_inr]
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
