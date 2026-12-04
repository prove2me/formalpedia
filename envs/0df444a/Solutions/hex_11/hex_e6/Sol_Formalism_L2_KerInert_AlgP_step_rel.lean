-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.step_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:39:52.952964+00:00
-- url     : https://prove2.me/submissions/20516d08-316a-4d1e-8da2-868dc1792838

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Theorems.hex_aa.hex_74.Thm_Formalism_L2_KerInert_AlgP_tp_rel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
open Formalism.L2.Th1.F
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (L : PeriodPair) (Q : ℂ) (m : ℕ) (hQ : Q ∉ L.lattice) (hP : ((m + 2 : ℕ) : ℂ) * Q ∉ L.lattice) :
    opU L (((m + 3 : ℕ) : ℂ) * Q) (sgStar L) 0 * opU L (((m + 1 : ℕ) : ℂ) * Q) (sgStar L) 0 =
      opU L Q (sgStar L) 0 ^ 2 * ((L.weierstrassP Q - L.weierstrassP (((m + 2 : ℕ) : ℂ) * Q)) *
        opU L (((m + 2 : ℕ) : ℂ) * Q) (sgStar L) 0 ^ 2) ∧
    deriv (opU L (((m + 3 : ℕ) : ℂ) * Q) (sgStar L)) 0 * opU L (((m + 1 : ℕ) : ℂ) * Q) (sgStar L) 0 +
      opU L (((m + 3 : ℕ) : ℂ) * Q) (sgStar L) 0 * deriv (opU L (((m + 1 : ℕ) : ℂ) * Q) (sgStar L)) 0 =
      opU L Q (sgStar L) 0 ^ 2 * ((L.weierstrassP Q - L.weierstrassP (((m + 2 : ℕ) : ℂ) * Q)) *
        (2 * opU L (((m + 2 : ℕ) : ℂ) * Q) (sgStar L) 0 * deriv (opU L (((m + 2 : ℕ) : ℂ) * Q) (sgStar L)) 0) -
          L.derivWeierstrassP (((m + 2 : ℕ) : ℂ) * Q) * opU L (((m + 2 : ℕ) : ℂ) * Q) (sgStar L) 0 ^ 2) := by
  have h := tp_rel L (((m + 2 : ℕ) : ℂ) * Q) Q hQ hP
  have e1 : ((m + 2 : ℕ) : ℂ) * Q + Q = ((m + 3 : ℕ) : ℂ) * Q := by push_cast; ring
  have e2 : ((m + 2 : ℕ) : ℂ) * Q - Q = ((m + 1 : ℕ) : ℂ) * Q := by push_cast; ring
  rw [e1, e2] at h
  exact h
end Formalism.L2.KerInert.AlgP
