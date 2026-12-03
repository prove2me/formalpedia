-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin.continuous_finPr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:29:29.228319+00:00
-- url     : https://prove2.me/submissions/648a3309-5c04-4d8e-8503-c420b7adc0e2

import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_2a.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_ExistsDenOfIsCompact
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_aa.hex_59.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EmbeddingTypeJumps
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Theorems.hex_41.hex_54.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_isModTopF
import Theorems.hex_fa.hex_24.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_addGrpF
import Theorems.hex_4f.hex_a9.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_isModTop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory (SS intOE intAd)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
theorem _root_.solution : Continuous (finPr (F := F) (E := E)) := by
  have := Unfold.isModTop (F := F) (E := E)
  have := isModTopF (F := F) (E := E)
  have := addGrpF (F := F) (E := E)
  exact IsModuleTopology.continuous_of_linearMapₛₗ (by exact continuous_snd) finPr
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
