-- Prove2me | solution 1 for Formalism.L2.KerInert.RepFrame.odd_finRotate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:03:34.960327+00:00
-- url     : https://prove2.me/submissions/a5768640-bd10-48bf-8a27-df0d947d8be1

import Definitions.hex_c1.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameLatMap
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Theorems.hex_6e.hex_54.Thm_Formalism_L2_KerInert_RepFrame_val_finRotate
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_69.hex_c9.Thm_Formalism_L2_G_Pend_mAt_mul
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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrame
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top Formalism.L2.KerInert.K1
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp Frm invF zOfX tw mAt rank_eq mAt_mul Pi Qi)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {p : ℕ} [Fact p.Prime] (X : Sys p) [IsFractionRing X.G.O X.G.Kf] (E : Formalism.L2.G.Pend.CEmbC X.G)
namespace Formalism.L2.KerInert.RepFrame
theorem _root_.solution {n : ℕ} (hn : Even n) (s : Fin n) : IsOddPos (finRotate n s) ↔ ¬ IsOddPos s := by
  obtain ⟨h, hh⟩ := hn
  show (finRotate n s).val % 2 = 1 ↔ ¬ s.val % 2 = 1
  rw [val_finRotate]
  have hs := s.isLt
  by_cases h1 : s.val + 1 = n
  · rw [if_pos h1]
    constructor
    · intro h2; exact absurd h2 (by decide)
    · intro h2; exfalso; apply h2; omega
  · rw [if_neg h1]
    constructor
    · intro h2 h3; omega
    · intro h2; omega
end Formalism.L2.KerInert.RepFrame
