-- Prove2me | Definitions.hex_71.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSectionIntegralFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSectionIntegralFrame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:35:12.397511+00:00
-- url     : https://prove2.me/theorems/71e33b82-7463-54f7-8c3d-d35c02bb0a40
-- title:
--   Archimedean Section Integral Frame
-- statement:
--   Definitions and structural lemmas for Archimedean Section Integral Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSectionIntegralFrame.lean

import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_70.hex_de.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsHorizontalGeneratorOfCharts_f0ad16e2bc421ec8
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_05.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstLengthArchSectionEqSmulOfSameWeightStatement
import Definitions.hex_dd.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanSectionFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
namespace GlobalTheory.FlatCore.Bdry
end GlobalTheory.FlatCore.Bdry


