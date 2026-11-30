-- Prove2me | Definitions.hex_4e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyEndomorphismsModular
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyEndomorphismsModular
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:15:37.70708+00:00
-- url     : https://prove2.me/theorems/4ecc8f44-16b3-5bd8-94f9-3f3d2d3ef05d
-- title:
--   Cayley Endomorphisms Modular
-- statement:
--   Definitions and structural lemmas for Cayley Endomorphisms Modular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CayleyEndomorphismsModular.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CasimirScalarOfCapelliDeterminantEigenvalueStatement
import Definitions.hex_4f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionExpandMatrixUnitsStatement
import Definitions.hex_e4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumDeterminantEigenvalueStatement
import Definitions.hex_aa.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyEndomorphismsUnitaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory
end GlobalTheory


