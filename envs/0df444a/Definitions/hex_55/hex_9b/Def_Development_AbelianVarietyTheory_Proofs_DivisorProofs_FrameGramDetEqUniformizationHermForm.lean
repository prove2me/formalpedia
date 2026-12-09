-- Prove2me | Definitions.hex_55.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameGramDetEqUniformizationHermForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameGramDetEqUniformizationHermForm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-09T00:18:34.351279+00:00
-- url     : https://prove2.me/theorems/559b18ac-3e39-5a78-bda4-3f31650c1c6c
-- title:
--   Frame Gram Det Eq Uniformization Herm Form
-- statement:
--   Definitions and structural lemmas for Frame Gram Det Eq Uniformization Herm Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameGramDetEqUniformizationHermForm.lean

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Definitions.hex_29.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ImDiagEqTrace
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_d3.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupAtUnit
import Definitions.hex_63.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UnifMetricScalar
import Definitions.hex_30.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPullEqOfLbIsoPow
import Definitions.hex_a5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtIffIsDerivAt0
import Definitions.hex_db.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSqNormEqDot
import Definitions.hex_13.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFibreUniformisationAppellHumbertUnitStatement
import Definitions.hex_e2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexFibreIsoUniversalGroupFramedPointStatement
import Definitions.hex_df.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearLiftPreservingAppellHumbertFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
namespace GlobalTheory.LieGram
end GlobalTheory.LieGram


