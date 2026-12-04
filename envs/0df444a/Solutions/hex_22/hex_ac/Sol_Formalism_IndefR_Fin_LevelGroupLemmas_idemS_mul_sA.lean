-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.idemS_mul_sA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:58:22.015489+00:00
-- url     : https://prove2.me/submissions/77af169c-c613-434b-a1c2-20f8d58aef78

import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_33.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TendstoCut
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
import Theorems.hex_48.hex_76.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_evalV_sglS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Filter Topology Classical
open scoped TensorProduct
open Formalism.IndefR.Datum
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution {A : Finset (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ A) :
    idemS A * sA v 1 = 0 := by
  refine Prod.ext (by show (0 : InfiniteAdeleRing F) * 0 = 0; rw [mul_zero]) ?_
  show sglS A * sglV v 1 = 0
  apply af_ext; intro w
  rw [map_mul, evalV_sglS, map_zero]
  by_cases h : w = v
  · subst h; rw [if_neg hv, zero_mul]
  · rw [sglV_ne v _ h, mul_zero]
end Formalism.IndefR.Fin.LevelGroupLemmas
