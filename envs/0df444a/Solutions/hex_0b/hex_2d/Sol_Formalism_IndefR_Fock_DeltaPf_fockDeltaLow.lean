-- Prove2me | solution 1 for Formalism.IndefR.Fock.DeltaPf.fockDeltaLow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:33:01.855428+00:00
-- url     : https://prove2.me/submissions/144ffa96-96dd-4424-b04c-8c5007d2f95f

import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
import Theorems.hex_bb.hex_2e.Thm_Formalism_IndefR_Fock_DeltaPf_fockDeltaLow_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DeltaPf
open Formalism.REAL
namespace Formalism.IndefR.Fock.DeltaPf
theorem _root_.solution (D : D7) : Formalism.IndefR.Fock.Delta.FockDeltaLow D := by
  unfold Formalism.IndefR.Fock.Delta.FockDeltaLow
  intro m n p q ap am h1 h2 h3 _ _
  unfold Formalism.IndefR.Fock.Delta.factProd
  exact fockDeltaLow_core m n p q ap am h1 h2 h3
end Formalism.IndefR.Fock.DeltaPf
