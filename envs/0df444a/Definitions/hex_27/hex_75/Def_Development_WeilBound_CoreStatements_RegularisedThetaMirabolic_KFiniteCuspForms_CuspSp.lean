-- Prove2me | Definitions.hex_27.hex_75.Def_Development_WeilBound_CoreStatements_RegularisedThetaMirabolic_KFiniteCuspForms_CuspSp
-- name    : Development_WeilBound_CoreStatements_RegularisedThetaMirabolic_KFiniteCuspForms_CuspSp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T10:32:17.998628+00:00
-- url     : https://prove2.me/theorems/2775d46b-ce48-5925-8f7b-44843a793a0c
-- title:
--   Cusp Sp
-- statement:
--   Definitions and structural lemmas for Cusp Sp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RegularisedThetaMirabolic/KFiniteCuspForms/CuspSp.lean

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_f4.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalOfL2CuspidalMemStatement
import Definitions.hex_8f.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothKFiniteCenterStatement
import Definitions.hex_58.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KFiniteL2SmoothRepresentative
import Definitions.hex_4d.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspDiscreteDecompositionGL
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_70.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GeneralHyps
import Definitions.hex_ea.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleCuspidalSmoothModuleStatement
import Definitions.hex_16.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSmoothModuleUniqueStatement
import Definitions.hex_19.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KFiniteVectorsDenseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
namespace RfCs.FrobeniusSplitPrimeDatum
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
end RfCs.FrobeniusSplitPrimeDatum
namespace RfCs
end RfCs
end


