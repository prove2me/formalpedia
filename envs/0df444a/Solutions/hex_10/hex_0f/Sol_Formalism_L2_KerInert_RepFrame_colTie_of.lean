-- Prove2me | solution 1 for Formalism.L2.KerInert.RepFrame.colTie_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:21:43.582415+00:00
-- url     : https://prove2.me/submissions/8b627c13-4e2e-4277-a2ec-6db31bd2c3a5

import Definitions.hex_c1.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameLatMap
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Theorems.hex_9f.hex_8d.Thm_Formalism_L2_KerInert_RepFrame_cols_of_trace
import Theorems.hex_f6.hex_09.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_lamC_embT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrame
open Formalism.MainNotions.FormalGroupSystem
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.KerInert.IntegralOrthonormalChange (embQ lamC_embT)
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (D : D7)
    (large₂ : ∀ j, X.Lt j → X.Lt (j + 1) → Submodule (𝓞 D.host.E) (Fin ((X.Pj j).m + 1) → D.host.E))
    (Lg' : ∀ j, X.Lt j → X.Lt (j + 1) → Submodule (𝓞 D.host.E) (Fin ((X.Pj (j + 1)).m + 1) → D.host.E))
namespace Formalism.L2.KerInert.RepFrame
theorem _root_.solution (hT : TraceTau D) (lam : Qbar →+* ℂ_[p]) : ColTie X hfin D large₂ Lg' lam :=
  fun _ _ _ _ _ _ b _ ho i i' => cols_of_trace D hT lam b ho i i'
end Formalism.L2.KerInert.RepFrame
