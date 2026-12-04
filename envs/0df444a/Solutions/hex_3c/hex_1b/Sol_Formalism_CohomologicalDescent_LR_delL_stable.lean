-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.delL_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:47:34.58366+00:00
-- url     : https://prove2.me/submissions/e959b5eb-0778-43e7-abf8-0b617a112f87

import Definitions.hex_31.hex_f4.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrjTransposeLift
import Definitions.hex_25.hex_3c.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LriEVPowCoe
import Definitions.hex_30.hex_c3.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrfcApplyWordAppendSingle
import Definitions.hex_ea.hex_40.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealOfSkeleton
import Theorems.hex_9a.hex_30.Thm_Formalism_CohomologicalDescent_LR_levZ_rowDiv
import Theorems.hex_16.hex_42.Thm_Formalism_CohomologicalDescent_LR_mem_MW
import Theorems.hex_0b.hex_a0.Thm_Formalism_CohomologicalDescent_LR_mem_locSpan
import Theorems.hex_b1.hex_57.Thm_Formalism_CohomologicalDescent_LR_rowDiv_one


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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution (l : ℕ) (hl : l.Prime) (p q w : ℕ) (lam2 : Fin q → ℕ) (b b' : Fin q)
    (u : (rationalBlockModuleSetting p q w lam2).W) (hu : u ∈ DelLR l hl p q w lam2) :
    (rationalBlockModuleSetting p q w lam2).EW b b' u ∈ DelLR l hl p q w lam2 := by
  obtain ⟨m, hm, hmu⟩ := (mem_locSpan _ _ _ _).1 hu
  refine (mem_locSpan _ _ _ _).2 ⟨m, hm, ?_⟩
  rw [← map_zsmul]
  rw [mem_MW] at hmu ⊢
  have e : ((((rationalBlockModuleSetting p q w lam2).EW b b' (m • u) : (rationalBlockModuleSetting p q w lam2).W) : VQ p q w lam2) :
      MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) =
      rowDiv ℚ (Fin.natAdd p b) (Fin.natAdd p b') 1 (((m • u : (rationalBlockModuleSetting p q w lam2).W) : VQ p q w lam2) :
        MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) := by
    rw [rowDiv_one]
    rfl
  rw [e]
  exact levZ_rowDiv p q w lam2 b b' 1 _ hmu
end Formalism.CohomologicalDescent.LR
