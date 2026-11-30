-- Prove2me | Definitions.hex_a0.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KugaGlueHolds
-- name    : Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KugaGlueHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T07:12:44.458132+00:00
-- url     : https://prove2.me/theorems/a00a8f89-7ae2-5ae1-b381-f22dc78784ba
-- title:
--   Kuga Glue Holds
-- statement:
--   Definitions and structural lemmas for Kuga Glue Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/KugaGluing/KugaGlueHolds.lean

import Definitions.hex_c3.hex_c5.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgCxDmatConj
import Definitions.hex_b4.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgCasDiff
import Definitions.hex_dd.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactCurveDerivative
import Definitions.hex_a0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorCompactActionDerivative
import Definitions.hex_cf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactDerivativeSeparatingDual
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
open scoped TensorProduct
namespace PositivityTheory.Rg.Cz
end PositivityTheory.Rg.Cz


