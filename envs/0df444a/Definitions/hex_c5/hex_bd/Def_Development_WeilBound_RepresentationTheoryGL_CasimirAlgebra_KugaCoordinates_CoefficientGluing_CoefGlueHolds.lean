-- Prove2me | Definitions.hex_c5.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CoefficientGluing_CoefGlueHolds
-- name    : Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CoefficientGluing_CoefGlueHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T06:27:53.598796+00:00
-- url     : https://prove2.me/theorems/c5bd6b47-5612-5914-b674-865f6bad8a7b
-- title:
--   Coef Glue Holds
-- statement:
--   Definitions and structural lemmas for Coef Glue Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/CoefficientGluing/CoefGlueHolds.lean

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_ed.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CompactUnitaryGroups_IsCompactUnitaryGroup
import Definitions.hex_6b.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CoefficientGluing_SumFinVal
import Definitions.hex_2f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitesimalCharacterQuantumDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct Classical
set_option linter.unusedSimpArgs false
namespace PositivityTheory.Rg.Cz.CGlue
end PositivityTheory.Rg.Cz.CGlue
namespace PositivityTheory.Rg.Cz
open CGlue
end PositivityTheory.Rg.Cz


