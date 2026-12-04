-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA.aa_ne
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:45:20.290699+00:00
-- url     : https://prove2.me/submissions/0409513b-c642-4d44-9fd2-7e6bfdce427e

import Mathlib
import Definitions.hex_84.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemHermitianStandardLatticeIffPairingIntegral
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_0d.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_HTAaLbMem
import Theorems.hex_26.hex_cd.Thm_Formalism_L2_SG_SplitPrimeNormLemmas_IntG_aaD_eq
import Theorems.hex_3f.hex_26.Thm_Formalism_L2_SG_SplitPrimeNormLemmas_IntG_ddS_ne_zero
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA
open Alg
variable {D : D7}
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
theorem solution (a : Fin D.R.rS) : aaD D a ≠ 0 := by
  rw [Formalism.L2.SG.SplitPrimeNormLemmas.IntG.aaD_eq]; exact inv_ne_zero (pow_ne_zero _ Formalism.L2.SG.SplitPrimeNormLemmas.IntG.ddS_ne_zero)
