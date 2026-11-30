-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.th_linK_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:25:03.418731+00:00
-- url     : https://prove2.me/submissions/c977b3f9-c0d5-4a73-b8bc-c85a8d806405

import Definitions.hex_cd.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThPosSubPosAdd
import Definitions.hex_2a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThLinKConst
import Theorems.hex_b2.hex_72.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_Aw_mem
import Theorems.hex_c4.hex_43.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_C
import Theorems.hex_25.hex_8c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_X
import Theorems.hex_60.hex_69.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_mul
import Theorems.hex_22.hex_9e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_pow
import Theorems.hex_ce.hex_6b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lamF altF)
variable {p : ℕ} [hp : Fact p.Prime] {n' r0 r1 : ℕ} (K' : Type) [Field K'] [Algebra (K0 p) K']
variable {K'} (vp : K')
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (w : WW p) (P : Finset (Fin n')) (a : Fin r0) (b : Fin r1) (k : ℕ) :
    IntR (Rp p K' vp) (linK K' w P a b k) := by
  unfold linK
  exact IntR_sum _ _ fun s _ => IntR_mul (IntR_C (R := Rp p K' vp) (th_Aw_mem vp w _))
    (IntR_pow (IntR_X (R := Rp p K' vp) _) _)
end Formalism.MainNotions.FormalGroupSystem.Pf
