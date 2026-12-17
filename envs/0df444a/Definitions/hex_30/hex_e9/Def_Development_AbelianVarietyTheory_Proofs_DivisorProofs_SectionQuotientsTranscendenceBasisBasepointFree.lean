-- Prove2me | Definitions.hex_30.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionQuotientsTranscendenceBasisBasepointFree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionQuotientsTranscendenceBasisBasepointFree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:07:11.685381+00:00
-- url     : https://prove2.me/theorems/30e9ba9e-9571-586b-95f0-e0cbbb45c9db
-- title:
--   Section Quotients Transcendence Basis Basepoint Free
-- statement:
--   Definitions and structural lemmas for Section Quotients Transcendence Basis Basepoint Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionQuotientsTranscendenceBasisBasepointFree.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_59.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingLocusAmpleSectionIsAffineModelStatement
import Definitions.hex_4c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranscendenceBasisSectionTupleQuotientsStatement
import Definitions.hex_6d.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralQuotientRingSectionTupleLocusStatement
import Definitions.hex_91.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjArithFunctionFieldCharZeroTrdegStatement
import Definitions.hex_9f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularNonvanishingLocusSectionPropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
namespace GlobalTheory.HSAmp
end GlobalTheory.HSAmp


