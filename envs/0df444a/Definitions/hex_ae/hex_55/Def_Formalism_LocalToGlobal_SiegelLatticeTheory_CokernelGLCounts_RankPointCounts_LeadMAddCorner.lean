-- Prove2me | Definitions.hex_ae.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadMAddCorner
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadMAddCorner
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T07:02:41.043073+00:00
-- url     : https://prove2.me/theorems/ae552f11-605e-5fb5-b1ec-7f2a7b6b648c
-- title:
--   Lead MAdd Corner
-- statement:
--   Definitions and structural lemmas for Lead MAdd Corner, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LeadMAddCorner.lean

import Definitions.hex_e2.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.Pf.PCount
open Formalism.MainNotions.S Formalism.L2.SG.Pf.AtPt
section LeadLemmas
variable {K K' : Type*} [CommRing K] [CommRing K']
end LeadLemmas
section Model
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
end Model
end Formalism.L2.SG.Pf.PCount


