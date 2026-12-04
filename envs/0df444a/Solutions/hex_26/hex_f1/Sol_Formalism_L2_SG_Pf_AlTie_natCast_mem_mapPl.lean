-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTie.natCast_mem_mapPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:05:55.650012+00:00
-- url     : https://prove2.me/submissions/a1237ecd-6414-4930-9753-9f6182dd2860

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_a6.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_AFTransport
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTiePl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.AlTie
theorem _root_.solution {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] (j : F ≃+* L)
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : ((n : 𝓞 L) ∈ (mapPl j v).asIdeal) ↔ ((n : 𝓞 F) ∈ v.asIdeal) := by
  rw [← map_natCast (RingOfIntegers.mapRingEquiv j) n, mem_mapPl]
end Formalism.L2.SG.Pf.AlTie
