-- Prove2me | Definitions.hex_e0.hex_9b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleEntriesOfKernelLaw
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleEntriesOfKernelLaw
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:44:53.238826+00:00
-- url     : https://prove2.me/theorems/e09b727d-5058-5683-98c6-b7609ace7762
-- title:
--   Admissible Entries Of Kernel Law
-- statement:
--   Definitions and structural lemmas for Admissible Entries Of Kernel Law, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AdmissibleEntriesOfKernelLaw.lean

import Definitions.hex_49.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_ThetaSeriesDataHypothesesBelowMaximalLevel
import Definitions.hex_38.hex_e0.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelCoupled
import Definitions.hex_27.hex_dd.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_LatticeShapeMiddleHolds
import Definitions.hex_9f.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FirstKernelSmallOfFrameTwist
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert.AdmLoc2
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend
section Law
variable {p : ℕ} [Fact p.Prime] (X : Sys p) [IsFractionRing X.G.O X.G.Kf] (E : CEmb X.G)
  (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (hst : FinStab X.Lv) (be : MvPowerSeries (Fin 2) (Formalism.L2.G.Pend.K0 p))
end Law
end Formalism.L2.KerInert.AdmLoc2
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker
open scoped TensorProduct
namespace Formalism.L2.KerInert.AdmLoc2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.PairingIndexBounds.F
open Formalism.L2.KerInert.AdmLoc (pendG CurveIn XiIn)
section At
open Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelCoupled
end At
end Formalism.L2.KerInert.AdmLoc2


