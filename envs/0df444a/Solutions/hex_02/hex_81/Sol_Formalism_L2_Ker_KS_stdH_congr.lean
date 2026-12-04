-- Prove2me | solution 1 for Formalism.L2.Ker.KS.stdH_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:05:47.347818+00:00
-- url     : https://prove2.me/submissions/8f2e4911-06ba-4fd4-9491-40f4327fa29f

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_fb.hex_a4.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_HalfPeriodStandardCM
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_35.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IsTorsionPointStandardCM
import Theorems.hex_84.hex_87.Thm_Formalism_L2_Th1_F_latticeOnly


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.MainNotions Formalism.L2.Col
open Formalism.L2.Th1.H (cmL CmOK kernel4 F0 stdLat alphaQ)
variable {L L' : PeriodPair} {ω₀ ω₀' : ℂ}
namespace Formalism.L2.Ker.KS
theorem _root_.solution (h : L.lattice = L'.lattice) (n : Type) [Fintype n] [DecidableEq n] :
    Formalism.L2.Th1.H.stdH L n = Formalism.L2.Th1.H.stdH L' n := by
  unfold Formalism.L2.Th1.H.stdH
  rw [(Formalism.L2.Th1.F.latticeOnly L L' h).2.2.2.1]
end Formalism.L2.Ker.KS
