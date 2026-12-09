-- Prove2me | Definitions.hex_4c.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaNonvanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaNonvanishing
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-09T18:49:43.610467+00:00
-- url     : https://prove2.me/theorems/4c4a15e4-e9b4-5e6c-92b4-fe30f819fd66
-- title:
--   Indefinite Scale Theta Nonvanishing
-- statement:
--   Definitions and structural lemmas for Indefinite Scale Theta Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteScaleThetaNonvanishing.lean

import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_c9.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealPins
import Definitions.hex_ad.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRowPlacementFiniteElementMatchesLevelsStatement
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarCoeffOfEqReverse
import Definitions.hex_bc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarCoeffEisensteinSeriesReversePolyStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RowPlacementReal
end GlobalTheory.RowPlacementReal


