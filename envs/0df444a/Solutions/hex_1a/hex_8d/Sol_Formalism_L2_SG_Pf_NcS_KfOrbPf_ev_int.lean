-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcS.KfOrbPf.ev_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:46:33.658153+00:00
-- url     : https://prove2.me/submissions/fb45f398-eede-4a95-b9a8-29d66619eb11

import Mathlib
import Definitions.hex_10.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSFinVolSk
import Definitions.hex_98.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSAdTup
import Definitions.hex_72.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSOmDecomp
import Definitions.hex_17.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_LatHat
import Definitions.hex_84.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RPGlue
import Definitions.hex_b7.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSKfOrb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.KfOrbPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol NumberField IsDedekindDomain
  MeasureTheory Topology Filter
open Formalism.L2.SG.Pf.NcS.FinVolSk
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.SG.Pf.NcS.KfOrbPf
theorem _root_.solution (x : F) : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, (algebraMap F (Fv F v) x) ∈ v.adicCompletionIntegers F :=
  (algebraMap F (Af F) x).2
end Formalism.L2.SG.Pf.NcS.KfOrbPf
