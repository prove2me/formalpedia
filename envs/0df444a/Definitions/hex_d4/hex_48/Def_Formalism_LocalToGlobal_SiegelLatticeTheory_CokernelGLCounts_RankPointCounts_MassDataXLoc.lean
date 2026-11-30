-- Prove2me | Definitions.hex_d4.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXLoc
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXLoc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:12:30.99014+00:00
-- url     : https://prove2.me/theorems/d448e92d-1aa7-5c2c-9b43-f7c195a0ecc5
-- title:
--   Mass Data XLoc
-- statement:
--   Definitions and structural lemmas for Mass Data XLoc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MassDataXLoc.lean

import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_fa.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FinJacAsm
import Definitions.hex_e8.hex_b5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocMassTyp
import Definitions.hex_b7.hex_71.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocJacOrd
import Definitions.hex_2d.hex_ae.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocJacTyp
import Definitions.hex_53.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PhiBijective
import Definitions.hex_6e.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllHolds
import Definitions.hex_7e.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_TwoPrimes
import Definitions.hex_48.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXLocJacHypLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets Formalism.L2.SG.LocVol
namespace Formalism.L2.SG.Pf.MassDataX
variable {D : D7} (X : HidaSetting D)
end Formalism.L2.SG.Pf.MassDataX


