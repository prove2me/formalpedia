-- Prove2me | solution 1 for Formalism.L2.KerInert.ISd.rep_self
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:21:49.32128+00:00
-- url     : https://prove2.me/submissions/4baf2cdb-a23b-4393-b067-8a4c122564c3

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Theorems.hex_72.hex_c6.Thm_Formalism_L2_KerInert_ISd_U_zero_pt
import Theorems.hex_1b.hex_4e.Thm_Formalism_L2_KerInert_ISd_good_one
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
theorem solution {Pt : VC D N N' → Prop} {G : VC D N N' → ℂ} (h0 : Pt 0) : Rep lam T Pt G G := by
  refine ⟨1, fun _ => 1, fun _ => 0, fun _ => good_one lam, fun _ => h0, ?_⟩
  funext z
  simp [U_zero_pt]
