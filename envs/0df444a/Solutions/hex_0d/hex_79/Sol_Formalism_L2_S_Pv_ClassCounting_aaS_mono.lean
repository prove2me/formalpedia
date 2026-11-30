-- Prove2me | solution 1 for Formalism.L2.S.Pv.ClassCounting.aaS_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:41:13.820556+00:00
-- url     : https://prove2.me/submissions/927bca91-20c9-4033-8624-b892eabc127b

import Definitions.hex_c9.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LatSpanLeSpan
import Definitions.hex_41.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_DdSPowLeOne
import Theorems.hex_4e.hex_93.Thm_Formalism_L2_S_Pv_ClassCounting_ddS_pow_le_one
import Theorems.hex_0e.hex_d0.Thm_PI_SRW_ddS_ne
import Theorems.hex_f2.hex_e0.Thm_PI_TermsAtPtFiniteW_FrameW_aaS_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.ClassCounting
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.TermsAtPtFiniteW
  PI.TermsAtPtFiniteW.HeisW PI.TermsAtPtFiniteW.LeviW PI.TermsAtPtFiniteW.FrameW Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.S.Pv.ClassCounting
theorem _root_.solution (D : D7) (a c : Fin D.R.rS) (h : c ≤ a) : aaS D a ≤ aaS D c := by
  rw [PI.TermsAtPtFiniteW.FrameW.aaS_eq, PI.TermsAtPtFiniteW.FrameW.aaS_eq]
  refine FractionalIdeal.inv_anti_mono (pow_ne_zero _ (PI.SRW.ddS_ne D)) (pow_ne_zero _ (PI.SRW.ddS_ne D)) ?_
  have e : ddS D ^ (D.R.rS - c.1) = ddS D ^ (D.R.rS - a.1) * ddS D ^ (a.1 - c.1) := by
    rw [← pow_add]
    congr 1
    have := a.2
    have : c.1 ≤ a.1 := h
    omega
  rw [e, FractionalIdeal.mul_le]
  intro i hi j hj
  have hj1 := ddS_pow_le_one D (a.1 - c.1) hj
  obtain ⟨o, ho⟩ := (FractionalIdeal.mem_one_iff _).mp hj1
  rw [← ho, mul_comm, ← Algebra.smul_def]
  exact Submodule.smul_mem _ o hi
end Formalism.L2.S.Pv.ClassCounting
