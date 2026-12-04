-- Prove2me | solution 1 for Formalism.L2.KerInert.ISd.rep_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:14:52.291052+00:00
-- url     : https://prove2.me/submissions/6dbf72b6-50b5-475d-b806-cf5744a8bab5

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Theorems.hex_6d.hex_e6.Thm_Formalism_L2_KerInert_ISd_rep_of_fintype
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ISd
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {D : D7} {N N' : ℕ} (T : Tor D)
variable {lam T}
namespace Formalism.L2.KerInert.ISd
theorem _root_.solution {Pt : VC D N N' → Prop} {G : VC D N N' → ℂ} {Q : Type*} [Fintype Q] (F : Q → VC D N N' → ℂ)
    (h : ∀ q, Rep lam T Pt (F q) G) : Rep lam T Pt (fun z => ∑ q, F q z) G := by
  classical
  choose m c s hc hs hF using h
  have e : (fun z => ∑ q, F q z) = fun z => ∑ i : (Σ q, Fin (m q)), c i.1 i.2 * U D T (s i.1 i.2) G z := by
    funext z
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hF q]
  rw [e]
  exact rep_of_fintype _ _ (fun i => hc _ _) (fun i => hs _ _)
end Formalism.L2.KerInert.ISd
