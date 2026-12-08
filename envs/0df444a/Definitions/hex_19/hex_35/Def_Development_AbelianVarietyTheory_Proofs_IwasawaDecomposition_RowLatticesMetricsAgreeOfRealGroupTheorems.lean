-- Prove2me | Definitions.hex_19.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowLatticesMetricsAgreeOfRealGroupTheorems
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowLatticesMetricsAgreeOfRealGroupTheorems
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T17:22:13.784724+00:00
-- url     : https://prove2.me/theorems/19359152-309b-55e0-9cf7-6222af373ce6
-- title:
--   Row Lattices Metrics Agree Of Real Group Theorems
-- statement:
--   Definitions and structural lemmas for Row Lattices Metrics Agree Of Real Group Theorems, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowLatticesMetricsAgreeOfRealGroupTheorems.lean

import Mathlib
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_a1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowSideDefinitionBothLevelsStatement
import Definitions.hex_4f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndefiniteSideRowLatticeAdoptedStatement
import Definitions.hex_e6.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IpMSmulMeasureSelf
import Definitions.hex_a6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajAtSmulRightOf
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
namespace GlobalTheory.Mem.R3
end GlobalTheory.Mem.R3


