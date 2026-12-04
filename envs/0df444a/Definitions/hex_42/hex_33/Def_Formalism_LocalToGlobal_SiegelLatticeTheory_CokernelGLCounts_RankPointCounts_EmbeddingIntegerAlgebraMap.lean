-- Prove2me | Definitions.hex_42.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_EmbeddingIntegerAlgebraMap
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_EmbeddingIntegerAlgebraMap
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T18:08:09.441293+00:00
-- url     : https://prove2.me/theorems/42333e09-792a-5a2f-8d36-6262c68e5699
-- title:
--   Embedding Integer Algebra Map
-- statement:
--   Definitions and structural lemmas for Embedding Integer Algebra Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/EmbeddingIntegerAlgebraMap.lean

import Mathlib
import Definitions.hex_89.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocalDenominators
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_b8.hex_93.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsBasisLocF
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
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
namespace Formalism.L2.SG.Pf.LocalDenominators
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def chat (p : PlF D) (w : (VS D).V →ₗ[D.host.E] D.host.E) (v : Vp D p) : (D.s.atP p).Ep :=
  ∑ j, (D.s.atP p).ιE (w ((VS D).frame j)) * v j
section Dict
variable (Zd : LocDat D) (p : PlF D)
instance finVS : FiniteDimensional D.host.E (VS D).V := Module.Finite.of_basis (VS D).frame
end Dict
end Formalism.L2.SG.Pf.LocalDenominators


