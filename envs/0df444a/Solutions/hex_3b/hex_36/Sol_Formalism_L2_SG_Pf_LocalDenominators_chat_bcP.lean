-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocalDenominators.chat_bcP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:14:21.010181+00:00
-- url     : https://prove2.me/submissions/c2dacdc7-79eb-42d4-8a35-d91b025b63fa

import Mathlib
import Definitions.hex_89.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocalDenominators
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_b8.hex_93.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsBasisLocF
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_42.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_EmbeddingIntegerAlgebraMap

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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocalDenominators
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.LocalDenominators
theorem _root_.solution (p : PlF D) (w : (VS D).V →ₗ[D.host.E] D.host.E) (y : (VS D).V) :
    chat p w (baseChange₂ D p y) = (D.s.atP p).ιE (w y) := by
  unfold chat
  conv_rhs => rw [← (VS D).frame.sum_repr y]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul, map_mul, mul_comm]
  rfl
end Formalism.L2.SG.Pf.LocalDenominators
